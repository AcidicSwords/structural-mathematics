# Run the verified compiler

From a checkout of the research branch, install the pinned Python dependencies in a virtual environment and make the pinned Lean toolchain available with `elan`. Lake reads the committed dependency lockfile.

```sh
python -m pip install -r requirements.txt
cd formal
lake exe cache get
cd ..
python tools/run_verified_compiler.py --source examples/compiler/two_mode.json --state "[1,0,0,0]" --word "[1,0]" --export check-logs/two-mode.cert.json
python tools/run_verified_compiler.py --source examples/compiler/shared_probe.json --state "[1,3]" --word "[0,0]"
```

The first query reports output `[5]` modulo eight, with 16 attainable classes. Changing the word to `[0,1]` gives `[1]`. The rectangular example has prime-integral rational entries and an independent affine uncertainty source with two rows, three columns and one shared probe. Its three integral generators represent the declared full-module probe contract.

To reuse the certificate on a new word, pass `--certificate check-logs/two-mode.cert.json` together with the independent source. Use `--code "[0,1]"` in place of a full initial state to start from attained Smith coordinates. The two coordinates of this example have sizes eight and two. The decoder pads the digits by zeros and multiplies the resulting row by the certificate's left Smith matrix. Lean proves that every in-range tuple gives a representative and that its class is exactly the set of full states having the same protected output after every word. At precision zero every coordinate has one choice. A precision or source edit requires replay for the newly requested scope. [Compact decoder theorem](../formal/SpectralCertificates/ExecutorCoordinates.lean)

The runner snapshots both input files, verifies the certificate, and executes the word through the reduced matrices. A second Lean replay checks the submitted state, word, protected output and compact initial and final coordinates against the source. Passing a compact input retains the caller's actual digits in this proof. The result includes the source, certificate and query digests, decoded precision, class count, generator count and uncertainty contract. A failed or capped replay reports its outcome before publishing a certified answer. [Input and matrix conventions](COMPILER_INPUT.md) · [Theorem and source ledger](workbench_ledger.json)
