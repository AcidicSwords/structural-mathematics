"""Exact pin-profile dominance and fiber-preserving equivalence.

Profiles are acquired for specified pin sets by scanning actual source edges
and blocks. No polynomial bound on the number of profiles, or on finding all
their representatives/multiplicities, is assumed. Every exterior atom counts,
including atoms that have no positive-block owner.
"""
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'matching_extension' / 'theory'))
from symbolic_matching import acquire_symbolic, verify_interface
from acquired_matching import satisfies


@dataclass(frozen=True)
class PinProfile:
    selected: tuple[int, ...]
    safe: bool
    covered_blocks: tuple[int, ...]
    forbidden_outside: tuple[int, ...]

    def key(self):
        return self.safe, self.covered_blocks, self.forbidden_outside


def acquire_profile(interface, selected):
    selected = tuple(selected)
    if any(type(v) is not int for v in selected):
        raise ValueError('Selected pins must be actual integer source identifiers.')
    selected = set(selected)
    if not selected <= set(interface.deleted):
        raise ValueError('Selected pins must belong to the acquired deletion set.')
    outside = set(interface.atoms).difference(interface.deleted)
    safe, forbidden = True, set()
    for a, b in interface.edges:
        if a in selected and b in selected:
            safe = False
        if a in selected and b in outside:
            forbidden.add(b)
        if b in selected and a in outside:
            forbidden.add(a)
    covered = tuple(i for i, block in enumerate(interface.blocks) if selected.intersection(block))
    return PinProfile(tuple(sorted(selected)), safe, covered, tuple(sorted(forbidden)))


def verify_profile(interface, profile, *, check_interface=True):
    if check_interface and not verify_interface(interface):
        return False
    if not isinstance(profile, PinProfile) or type(profile.safe) is not bool:
        return False
    if any(not isinstance(items, tuple) or any(type(v) is not int for v in items)
           for items in (profile.selected, profile.covered_blocks, profile.forbidden_outside)):
        return False
    try:
        return profile == acquire_profile(interface, profile.selected)
    except ValueError:
        return False


def dominates(first: PinProfile, second: PinProfile):
    """Every first-pinned model transfers to second, retaining its exterior."""
    return (first.safe and second.safe
            and set(first.covered_blocks) <= set(second.covered_blocks)
            and set(second.forbidden_outside) <= set(first.forbidden_outside))


def equivalent(first: PinProfile, second: PinProfile):
    return first.safe and second.safe and first.key() == second.key()


def transfer_model(interface, first_selected, second_selected, values):
    """Overwrite D only. This is also the map for the exact-profile bijection."""
    first, second = acquire_profile(interface, first_selected), acquire_profile(interface, second_selected)
    if not dominates(first, second):
        raise ValueError('Safety, coverage or outside-blocker dominance is absent.')
    if (any(type(value) is not bool for value in values.values())
            or not satisfies(interface.formula, values)
            or any(values.get(v, False) != (v in first.selected) for v in interface.deleted)):
        raise ValueError('Expected a source model with the first exact pin assignment.')
    out = {v: (v in second.selected) if v in interface.deleted else values.get(v, False)
           for v in interface.atoms}
    assert satisfies(interface.formula, out)
    assert all(out[v] == values.get(v, False) for v in interface.atoms if v not in interface.deleted)
    return out
