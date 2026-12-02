"""Portable access to the separately frozen verification package.

Set VQCC_RESEARCH_ROOT to the directory containing certify_invsqrt.py,
math_bridge/, and invsqrt/ when these research scripts are relocated. Set
VQCC_TRACE_ROOT only if record_trace.py is not in the sibling math/ directory.
"""
from __future__ import annotations
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
_candidates = [HERE.parents[1] / 'contextual_compilation',
               HERE.parents[1] / 'quantum-research']
_default = next((p for p in _candidates if (p / 'certify_invsqrt.py').is_file()), _candidates[-1])
RESEARCH_ROOT = Path(os.environ.get('VQCC_RESEARCH_ROOT', str(_default))).resolve()
TRACE_ROOT = Path(os.environ.get('VQCC_TRACE_ROOT', str(HERE.parent / 'math'))).resolve()
CHECKER_ROOT = RESEARCH_ROOT / 'math_bridge'
if not (RESEARCH_ROOT / 'certify_invsqrt.py').is_file():
    raise RuntimeError('Set VQCC_RESEARCH_ROOT to the frozen verification package directory')
if not (TRACE_ROOT / 'record_trace.py').is_file():
    raise RuntimeError('Set VQCC_TRACE_ROOT to the directory containing record_trace.py')
sys.path[:0] = [str(TRACE_ROOT), str(RESEARCH_ROOT),
               str(RESEARCH_ROOT / 'invsqrt'), str(CHECKER_ROOT)]
import record_trace as _trace
import certify_invsqrt
from macro_certificates import parse, reads_writes, Refused


def load_checker():
    return _trace.load_checker(CHECKER_ROOT)


def trace_program(*args, **kwargs):
    kwargs.setdefault('checker_directory', CHECKER_ROOT)
    return _trace.trace_program(*args, **kwargs)
