"""Check the factored degree-six carry observer on the actual inverse trajectory."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def mul(a,b):
    result=set()
    for x in a:
        for y in b:
            z=x|y
            if z in result:result.remove(z)
            else:result.add(z)
    return result


def evaluate(poly,q,domain):
    result=0
    for monomial in poly:
        term=domain
        while monomial:
            bit=monomial&-monomial
            term &= q[bit.bit_length()-1]
            monomial ^= bit
        result ^= term
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--runtime',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    if a.output.exists():raise FileExistsError(a.output)
    source_sha='19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
    runtime_sha='c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'
    if sha(a.source)!=source_sha or sha(a.runtime/'kickmix.so')!=runtime_sha:
        raise ValueError('Source or native runtime differs from the retained source.')
    inverse=a.repo/'competitions/google-verifiable-quantum-circuit-compilation/trajectory_compilation/inverse'
    sys.path[:0]=[str(inverse),str(a.runtime)]
    import kickmix
    import contextual_layer as context
    from trajectory_span import MAXIMUM,load_checker
    checker=load_checker()
    circuit=kickmix.Circuit.from_file(a.source)
    H={1<<8,1<<9,(1<<8)|(1<<9),(1<<8)|(1<<29),(1<<9)|(1<<29)}
    C=set(H);results=[]
    stages=[(6138,24,23,25),(6147,35,10,31),(6156,24,11,0),(6165,35,34,1)]
    for k,(cut,carry,control,other) in enumerate(stages):
        if k:
            _,_,prev_a,prev_s=stages[k-1]
            A={1<<prev_a};S={1<<prev_s}
            C=mul(A,{0}^S)^mul({0}^A^S,C)
        chart=context.chart_at(circuit,cut);q=chart['quantum'];domain=chart['domain']
        assert evaluate(C,q,domain)==q[carry]
        assert not any(term&(1<<control) or term&(1<<carry) for term in C)
        G=mul({1<<other},{1<<36}^C)
        assert evaluate(G,q+[q[carry]^q[control]],domain)==q[control]&q[other]
        degree=max(term.bit_count() for term in G)
        results.append({'cut':cut,'carry_wire':carry,'updated_control':control,'other_control':other,
            'quotient_variable_r':'q'+str(carry)+' XOR q'+str(control),
            'carry_anf_terms':len(C),'observer_anf_terms':len(G),'ambient_observer_degree':degree,
            'carry_polynomial':[hex(m) for m in sorted(C)],
            'observer_polynomial':[hex(m) for m in sorted(G)],
            'legal_inputs_checked':MAXIMUM,'carry_equality':True,'observer_equality':True,
            'scope':'Exact degree of this displayed ambient polynomial, an upper bound on minimum degree on the reached quotient.'})
    truth=[]
    for x in range(2):
        for s in range(2):
            prop=1^x^s;gen=x&(1^s)
            assert not(prop&gen)
            for c in range(2):
                b=x^s^c
                expected=(x&b)^(x&c)^(b&c)
                assert expected==gen^(prop&c)
                assert expected==((x^c)&(x^s))^c
            truth.append({'addend':x,'sum':s,'p':prop,'g':gen,
                          'operator':'identity' if prop else 'constant '+str(gen)})
    modules=[module for module in list(sys.modules.values()) if module is not None]
    modules.append(checker)
    project_sources={Path(module.__file__).resolve() for module in modules
                     if getattr(module,'__file__',None) and str(module.__file__).endswith('.py')
                     and Path(module.__file__).resolve().is_relative_to(a.repo.resolve())}
    checker_bindings={str(path.relative_to(a.repo.resolve())):sha(path) for path in sorted(project_sources)}
    result={'status':'PASS_EXACT_FACTORED_DEGREE_SIX_CARRY_OBSERVER',
        'source_sha256':source_sha,'runtime_sha256':sha(a.runtime/'kickmix.so'),
        'script_sha256':sha(__file__),'context_checker_sha256':sha(inverse/'contextual_layer.py'),
        'trace_checker_sha256':sha(inverse/'trajectory_span.py'),
        'imported_project_python_bindings':checker_bindings,
        'initial_carry':'H=q8+q9+q8*q9+q8*q29+q9*q29',
        'recurrence':'C_next=a*(1+s)+(1+a+s)*C',
        'single_product_recurrence':'C_next=(a+C)*(a+s)+C',
        'operator_composition':'(p2,g2) compose (p1,g1)=(p2*p1,g2+p2*g1)',
        'three_operators':truth,'stages':results,
        'scope':'Source-bound exact representation. This demonstrates expansion avoided by retaining the carry; the retained source already uses one product per step. No new circuit savings or transfer of the unrelated ABCABC complexity exponent.'}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'degrees':[r['ambient_observer_degree'] for r in results],
        'anf_terms':[r['observer_anf_terms'] for r in results]},indent=2))


if __name__=='__main__':main()
