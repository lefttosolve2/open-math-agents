"""Synthetic materiality-contract experiment; not an authority adapter or scorer.
No external payload is a certified fact merely because it matches this schema.
"""
from dataclasses import dataclass
COMMON=frozenset({'exact_checked_artifact','accepted_verification','trusted_canonical_scope','complete_prior_effect_census','chronology_resolved','equivalence_resolved','effect_comparison_complete'})
ROUTES={
 'A01':frozenset({'exact_root_target','prior_unresolved','complete_resolution'}),
 'A03':frozenset({'canonical_partial_domain','verified_new_portion','nonredundant_to_known_results'}),
 'A04':frozenset({'independent_lemma','verified_use_or_preexisting_obligation_removed'}),
 'A05':frozenset({'preexisting_step','verified_step_discharge','reduction_lineage_reconciled'}),
 'A06':frozenset({'canonical_special_case','verified_case_resolution','nonredundant_to_known_results'}),
 'C02':frozenset({'dated_source_bound','exact_source_application','verified_new_transfer'}),
 'C07':frozenset({'prior_attributed_handoff','exact_downstream_use','verified_new_transfer'}),
}
NEGATIVE=frozenset({'same_effect_already_covered','nonindependent_effect','artificial_scope_without_independent_use'})
FACTS=COMMON|frozenset().union(*ROUTES.values())|NEGATIVE
@dataclass(frozen=True)
class Fixture:
    id:str
    category:str
    true:frozenset
    false:frozenset=frozenset()

def assess(f):
    if type(f) is not Fixture or type(f.id) is not str or not f.id or f.category not in ROUTES or type(f.true) is not frozenset or type(f.false) is not frozenset or not (f.true|f.false)<=FACTS or f.true&f.false:raise ValueError('invalid synthetic facts')
    required=COMMON|ROUTES[f.category]
    missing=required-f.true-f.false
    contradicted=required&f.false
    # Do not let an unverified claim or incomplete overlap census become a definitive no-credit outcome.
    if missing:status='pending_missing_materiality_evidence'
    elif contradicted:status='fixture_predicate_not_satisfied'
    elif f.true&NEGATIVE:status='fixture_no_independent_effect'
    elif NEGATIVE-f.false:status='pending_exclusion_evidence'
    else:status='fixture_materiality_supported_rate_pending'
    return dict(id=f.id,category=f.category,status=status,missing=sorted(missing),contradicted=sorted(contradicted),unknown_exclusions=sorted(NEGATIVE-f.true-f.false),valuation_minor=None,entitlement_minor=None,earned=False,issuance_enabled=False,actual_awards=0)

def valid(cat):return Fixture('valid-'+cat,cat,COMMON|ROUTES[cat],NEGATIVE)
