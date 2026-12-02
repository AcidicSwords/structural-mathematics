"""Fit several history-dependent updates on one exact direction quotient.

This module consumes complete finite truth columns, not sampled fit evidence.
Given F(x)=A*x+V*f(x)+c, it constructs a reversible ambient extension when
every coordinate of A^-1 V f factors through x modulo im(A^-1 V).
The extension is synthesized as commuting quadratic shears in that frame.
"""
from __future__ import annotations
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'inverse'))
import contextual_layer as single
import contract_and_layers as local
from trajectory_span import Span


def evaluate_linear(row, columns, domain):
    result=domain if row>>len(columns)&1 else 0
    for j,column in enumerate(columns):
        if row>>j&1:result^=column
    return result


def source_map(lines, chart, domain, target):
    """Exact branch maps for one clean target and one later HMR.

    Nonlinear product atoms retain their actual chronological truth tables.
    The final output is affine in initial coordinates and those atoms; this
    does not assert that the atoms are independent or degree two in inputs.
    """
    if chart[target]:return {'status':'DIRTY_ENTRY_TARGET'}
    wires=[q for q in range(len(chart))if q!=target];n=len(wires)
    initial=[0]*len(chart)
    for j,q in enumerate(wires):initial[q]=1<<j
    branches=[]
    for outcome in (0,1):
        formal=initial.copy();actual=chart.copy();products=[];phase=0;bits={};stack=[True];measured=None
        for index,line in enumerate(lines):
            op,args,guard=local.parse(line)
            if guard is not None and guard not in bits:return {'status':'EXTERNAL_CLASSICAL_GUARD','index':index}
            active=stack[-1] and (guard is None or bits[guard])
            if op=='PUSH_CONDITION':stack.append(active);continue
            if op=='POP_CONDITION':
                if len(stack)==1:return {'status':'UNMATCHED_SCOPE'}
                stack.pop();continue
            if not active:continue
            q=[int(x[1:])for x in args if x.startswith('q')]
            if op=='X':formal[q[0]]^=1<<n;actual[q[0]]^=domain
            elif op=='CX':formal[q[1]]^=formal[q[0]];actual[q[1]]^=actual[q[0]]
            elif op=='SWAP':
                formal[q[0]],formal[q[1]]=formal[q[1]],formal[q[0]]
                actual[q[0]],actual[q[1]]=actual[q[1]],actual[q[0]]
            elif op=='CCX':
                product=actual[q[0]]&actual[q[1]]
                formal[q[2]]^=1<<(n+1+len(products));products.append(product);actual[q[2]]^=product
            elif op=='HMR':
                if measured is not None or q!=[target]:return {'status':'MORE_THAN_ONE_OR_OTHER_MEASUREMENT'}
                measured=int(args[1][1:]);bits[measured]=outcome
                if outcome:phase^=actual[target]
                formal[target]=actual[target]=0
            elif op in {'Z','CZ','CCZ','NEG'}:
                term=domain
                for i in q:term&=actual[i]
                phase^=term
            elif op=='R':
                if actual[q[0]]:return {'status':'INVALID_RESET_ON_CHART','index':index}
                formal[q[0]]=actual[q[0]]=0
            elif op in {'BIT_INVERT','BIT_STORE0','BIT_STORE1'}:
                b=int(args[0][1:])
                if op=='BIT_INVERT' and b not in bits:return {'status':'EXTERNAL_CLASSICAL_UPDATE','index':index,'bit':b}
                bits[b]=(1-bits[b])if op=='BIT_INVERT'else int(op=='BIT_STORE1')
            else:return {'status':'UNSUPPORTED_OPERATION','op':op,'index':index}
        if measured is None or len(stack)!=1:return {'status':'INCOMPLETE_MEASURED_WINDOW'}
        branches.append((formal,actual,products,phase,bits))
    if branches[0][:3]!=branches[1][:3]:return {'status':'RECORD_DEPENDENT_VALUE_MAP'}
    if branches[0][3]or branches[1][3]:
        return {'status':'NONZERO_RESIDUAL_PHASE','phase_one_count':[x[3].bit_count()for x in branches]}
    formal,actual,products,_,_=branches[0]
    written_bits=set().union(*(branch[4] for branch in branches))
    if formal[target]or actual[target]:return {'status':'TARGET_NOT_CLEARED'}
    return {'status':'EXACT_VALUE_AND_PHASE_MAP','wires':wires,'formal':formal,
            'actual':actual,'products':products,'written_bits':sorted(written_bits),'target':target}


def basis_coordinates(vectors):
    pivots={};basis=[]
    for original in vectors:
        value=original;coefficient=0
        while value:
            p=value.bit_length()-1
            if p not in pivots:
                index=len(basis);basis.append(original)
                pivots[p]=(value,coefficient^(1<<index));break
            v,c=pivots[p];value^=v;coefficient^=c
    coordinates=[]
    for value in vectors:
        coefficient=0
        while value:
            v,c=pivots[value.bit_length()-1];value^=v;coefficient^=c
        coordinates.append(coefficient)
    for value,coefficient in zip(vectors,coordinates,strict=True):
        check=0
        for j,v in enumerate(basis):
            if coefficient>>j&1:check^=v
        assert value==check
    return basis,coordinates


def quotient_frame(basis, dimension, wires):
    """L maps each basis vector of W to its own physical pivot unit vector."""
    rows=[sum(((v>>i)&1)<<j for j,v in enumerate(basis))for i in range(dimension)]
    linear=[1<<i for i in range(dimension)];pivots=[];gates=[]
    for j in range(len(basis)):
        p=next(i for i in range(dimension)if i not in pivots and rows[i]>>j&1)
        pivots.append(p)
        for i in range(dimension):
            if i!=p and rows[i]>>j&1:
                rows[i]^=rows[p];linear[i]^=linear[p]
                gates.append(f'CX q{wires[p]} q{wires[i]}')
    assert rows==[1<<pivots.index(i)if i in pivots else 0 for i in range(dimension)]
    return pivots,linear,gates


def synthesize(mapped, chart, domain, completion_choice=0):
    if mapped['status']!='EXACT_VALUE_AND_PHASE_MAP':return mapped,None
    wires=mapped['wires'];n=len(wires);formal=mapped['formal'];products=mapped['products']
    rows=[formal[q]&((1<<n)-1)for q in wires]
    constants=sum(((formal[q]>>n)&1)<<i for i,q in enumerate(wires))
    output_vectors=[]
    for k in range(len(products)):
        v=sum(((formal[q]>>(n+1+k))&1)<<i for i,q in enumerate(wires))
        output_vectors.append(v)
    output_basis,coefficients=basis_coordinates(output_vectors)
    columns=[chart[q]for q in wires]
    targets=[0]*len(output_basis)
    for product,coefficient in zip(products,coefficients,strict=True):
        for j in range(len(output_basis)):
            if coefficient>>j&1:targets[j]^=product
    inverse=local.inverse(rows);completion=[]
    if inverse is None:
        vpivots,output_frame,_=quotient_frame(output_basis,n,wires)
        transformed=[]
        for form in output_frame:
            value=0
            for i,row in enumerate(rows):
                if form>>i&1:value^=row
            transformed.append(value)
        span=Span()
        for i,row in enumerate(transformed):
            if i not in vpivots:span.add(row,i)
        if len(span.rows)!=n-len(output_basis):
            return {'status':'RANK_DEFICIENT_AUGMENTED_OUTPUT','products':len(products)},None
        adjusted=transformed.copy()
        for j,p in enumerate(vpivots):
            if span.reduce(adjusted[p])[0]:span.add(adjusted[p],p);continue
            choices=[1<<((i+completion_choice)%n)for i in range(n)]
            replacement=next((x for x in choices if span.reduce(x)[0]),None)
            if replacement is None:raise ValueError('Failed exact basis completion')
            correction=adjusted[p]^replacement
            completion.append({'pivot':p,'linear_correction':hex(correction)})
            targets[j]^=evaluate_linear(correction,columns,domain)
            adjusted[p]=replacement;span.add(replacement,p)
        output_inverse=local.inverse(output_frame);assert output_inverse is not None
        rows=[]
        for form in output_inverse:
            value=0
            for i,row in enumerate(adjusted):
                if form>>i&1:value^=row
            rows.append(value)
        inverse=local.inverse(rows);assert inverse is not None
    basis=[sum(((row&v).bit_count()%2)<<i for i,row in enumerate(inverse))for v in output_basis]
    pivots,linear,frame=quotient_frame(basis,n,wires)
    quotient_indices=[i for i in range(n)if i not in pivots]
    quotient=[evaluate_linear(linear[i],columns,domain)for i in quotient_indices]
    quotient_wires=[wires[i]for i in quotient_indices]
    span=Span();span.add(domain,())
    for i,column in enumerate(quotient):span.add(column,(i,))
    for i,j in combinations(range(len(quotient)),2):span.add(quotient[i]&quotient[j],(i,j))
    proposed=[];gates=frame.copy();paid=0;polys=[]
    for j,target in enumerate(targets):
        solution=span.solve(target)
        if solution is None:
            return {'status':'NO_QUADRATIC_ON_COMMON_QUOTIENT','products':len(products),
                    'direction_rank':len(basis),'quotient_dimension':len(quotient),'feature_rank':len(span.rows),
                    'failed_output':j,'affine_completion':completion,'completion_choice':completion_choice},None
        polynomial={sum(1<<i for i in term)for term in solution}
        actual=single.evaluate(polynomial,quotient,domain)
        assert actual==target
        factors,remaining=single.factor_quadratic(polynomial,len(quotient));paid+=len(factors)
        physical_target=wires[pivots[j]]
        for a,b in factors:gates.extend(single.pair_gates(a,b,quotient_wires,physical_target))
        for term in sorted(remaining):
            gates.append(f'CX q{quotient_wires[term.bit_length()-1]} q{physical_target}'if term else f'X q{physical_target}')
        polys.append({'polynomial':[hex(m)for m in sorted(polynomial)],'factors':[[hex(a),hex(b)]for a,b in factors],
                      'linear':[hex(m)for m in sorted(remaining)]})
    gates.extend(reversed(frame));gates.extend(local.affine_gates(rows,constants,wires))
    # Check the emitted gates independently on the complete truth columns.
    final=chart.copy()
    for line in gates:
        op,args,guard=local.parse(line);assert guard is None
        q=[int(x[1:])for x in args]
        if op=='CX':final[q[1]]^=final[q[0]]
        elif op=='CCX':final[q[2]]^=final[q[0]]&final[q[1]]
        elif op=='SWAP':final[q[0]],final[q[1]]=final[q[1]],final[q[0]]
        elif op=='X':final[q[0]]^=domain
        else:raise ValueError(op)
    assert final==mapped['actual']
    return {'status':'EXACT_COMPLETE_CHART_EXTENSION','paid_before':len(products),'paid_after':paid,
            'direction_rank':len(basis),'direction_basis':[hex(v)for v in basis],
            'quotient_dimension':len(quotient),'feature_rank':len(span.rows),'polynomials':polys,
            'input_assignments':domain.bit_count(),'emitted_gate_count':len(gates),
            'affine_completion':completion,'completion_choice':completion_choice,
            'both_outcomes_zero_phase':True,'emitted_complete_chart_output_equal':True},gates
