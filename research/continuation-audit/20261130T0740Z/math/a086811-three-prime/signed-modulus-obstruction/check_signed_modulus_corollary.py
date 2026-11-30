#!/usr/bin/env python3
"""Bind the independently reviewed Fourier premise and check rational consequences.

Does not recompute its1023 trigonometric factors or produce witness degrees.
"""
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from pathlib import Path
import hashlib,json

HERE=Path(__file__).resolve().parent
INPUTS={
 '../canonical-cutoff/inputs/FINITE_MODULUS_OBSTRUCTION.md':'823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521',
 '../canonical-cutoff/INDEPENDENT_REVIEW.json':'28955e0c1486342bd7710b48307b480569fc0a7702d7e073232e0c4bc0323483',
 '../canonical-cutoff/independent_cutoff_review.py':'d467564482b4a4019d61030551c568dd84318d5394d70f365085b701fa37a084',
}


def main():
 for name,value in INPUTS.items():assert hashlib.sha256((HERE/name).read_bytes()).hexdigest()==value
 receipt=json.loads((HERE/'../canonical-cutoff/INDEPENDENT_REVIEW.json').read_text())
 assert receipt['status']=='PASS' and receipt['author_code_imported'] is False
 premise=receipt['inherited_fourier_premise_recomputed']
 assert premise['factors_checked']==1023
 den=premise['rational_enclosure']['denominator']
 lower,upper=(Q(a,den) for a in premise['rational_enclosure']['numerators'])
 assert Q(1,40)<lower<=upper<Q(1,30)
 primes=(3,5,7,11,13,17,19,23,29,31)
 assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in primes)
 M=prod(primes);K=premise['primitive_root_numerator']
 assert M==100280245065 and M%2 and gcd(M,K)==1
 Z=prod((Q(p+1,p) for p in primes),start=Q(1))
 t0=prod((Q(p-1,p) for p in primes),start=Q(1))
 assert Z==Q(2548039680,955049953)<3 and 0<t0<1
 positive=Q(29,12)/Z;negative=-Q(31,12)/Z
 assert positive==Q(27696448637,30576476160)>Q(9,10)
 assert negative==-Q(29606548543,30576476160)<-Q(9,10)
 assert negative<Q(-1,6) and positive>0
 out={'schema':'signed-modulus-fourier-corollary-v1',
      'status':'RATIONAL_CONSEQUENCES_CHECKED_FROM_INDEPENDENTLY_REVIEWED_PREMISE',
      'bound_inputs_sha256':INPUTS,'M':M,'prime_factors':primes,'K':K,
      'Z_M':str(Z),'residue_zero_value':str(t0),'residue_one_value':str(Z),
      'reviewed_M_times_derivative_interval':[str(lower),str(upper)],
      'fourier_modulus_strict_lower_multiplier':30,
      'positive_coefficient_exists_above':'31/2','negative_coefficient_exists_below':'-29/2',
      'even_positive_kernel_exists_above':str(positive),
      'even_negative_kernel_exists_below':str(negative),
      'witness_degree_interval_open':[M,3*M],'specific_degrees_computed':False,
      'not_canonical_reason':'The fixed support stops at31 and omits37 although both witness degrees exceed M.',
      'reviewed_sine_factors_recomputed_by_this_script':False}
 (HERE/'SIGNED_MODULUS_COROLLARY.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
 print(json.dumps(out,indent=2))


if __name__=='__main__':main()
