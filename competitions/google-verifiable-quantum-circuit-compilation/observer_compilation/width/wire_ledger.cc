// Stream the actual native KMX once; retain operand roles for every quantum wire.
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

struct Wire {
    uint64_t first = 0, last = 0, mentions = 0, first_obstruction = 0;
    std::string first_text, last_text, obstruction_text;
    std::map<std::string, uint64_t> roles;
};

std::string quote(const std::string& value) {
    std::string result = "\"";
    for (char c : value) {
        if (c == '\\' || c == '"') result += '\\';
        if (c == '\t') result += "\\t";
        else if (c == '\r') result += "\\r";
        else result += c;
    }
    return result + "\"";
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: wire_ledger SOURCE.kmx");
    std::ifstream stream(argv[1]);
    if (!stream) throw std::runtime_error("cannot open KMX");
    std::array<Wire, 900> wires;
    std::array<bool, 900> registered{};
    std::string line;
    uint64_t line_number = 0;
    while (std::getline(stream, line)) {
        ++line_number;
        const auto end = line.find(' ');
        const std::string op = line.substr(0, end);
        if (op == "REGISTER" || op == "INFO_TAG") continue;
        std::vector<int> operands;
        for (size_t i = end == std::string::npos ? line.size() : end; i < line.size(); ++i) {
            if (line[i] != 'q' || (i && !std::isspace(static_cast<unsigned char>(line[i-1])))) continue;
            size_t j = i + 1;
            if (j == line.size() || !std::isdigit(static_cast<unsigned char>(line[j]))) continue;
            int number = 0;
            while (j < line.size() && std::isdigit(static_cast<unsigned char>(line[j]))) {
                number = 10 * number + (line[j] - '0');
                ++j;
            }
            if (j < line.size() && !std::isspace(static_cast<unsigned char>(line[j])))
                throw std::runtime_error("malformed wire token");
            if (number < 0 || number >= 900) throw std::runtime_error("unexpected quantum wire");
            operands.push_back(number);
            i = j - 1;
        }
        if (op == "APPEND_TO_REGISTER") {
            for (int q : operands) registered[q] = true;
            continue;
        }
        for (size_t index = 0; index < operands.size(); ++index) {
            auto& wire = wires[operands[index]];
            std::string role = op + ":";
            if (op == "CX") role += index == 0 ? "control" : "target";
            else if (op == "CCX") role += index < 2 ? "control" : "target";
            else if (op == "HMR") role += "value";
            else role += "operand" + std::to_string(index);
            ++wire.roles[role];
            ++wire.mentions;
            if (!wire.first) { wire.first = line_number; wire.first_text = line; }
            wire.last = line_number;
            wire.last_text = line;
            const bool simple_product_role = role == "CCX:target" || role == "CX:control" || role == "HMR:value";
            if (!simple_product_role && !wire.first_obstruction) {
                wire.first_obstruction = line_number;
                wire.obstruction_text = line;
            }
        }
    }
    if (!stream.eof()) throw std::runtime_error("KMX read ended before EOF");
    std::cout << "{\"physical_kmx_lines\":" << line_number << ",\"wires\":[";
    for (int q = 0; q < 900; ++q) {
        const auto& wire = wires[q];
        if (q) std::cout << ',';
        std::cout << "{\"q\":" << q << ",\"registered_input\":" << (registered[q] ? "true" : "false")
                  << ",\"first_use\":" << wire.first << ",\"last_use\":" << wire.last
                  << ",\"mentions\":" << wire.mentions << ",\"first_instruction\":" << quote(wire.first_text)
                  << ",\"last_instruction\":" << quote(wire.last_text)
                  << ",\"first_outside_simple_product_roles\":" << wire.first_obstruction
                  << ",\"obstruction_instruction\":" << quote(wire.obstruction_text) << ",\"roles\":{";
        bool first = true;
        for (const auto& [role, count] : wire.roles) {
            if (!first) std::cout << ',';
            first = false;
            std::cout << quote(role) << ':' << count;
        }
        std::cout << "}}";
    }
    std::cout << "]}\n";
}
