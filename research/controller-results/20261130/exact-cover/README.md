# Exact cover cost of the strict-domination example

The twelve-vertex graph F has **tau(F,4) = 9**. The existing nine-set upper
witness is matched by a compact packing certificate: nine proper-coloring
requirements have pairwise disjoint eligible families of maximal independent
sets. One independent set can satisfy at most one of those requirements.

The complete proof, exact graph and witnesses, and standard-library verifier
are in [graph_exact_cover](graph_exact_cover/README.md). The independent
structural proof and its separate checker are in
[graph_exact_cover_review](graph_exact_cover_review/ORDINARY_LOWER_BOUND.md).

The upper checker visits all 30,096 labeled proper four-colorings and all
120,384 coloring/apex requirements. The lower certificate uses six forced
singletons and three disjoint pairs of eligible maximal sets. Completeness
of the eighteen maximal sets is established both by finite subset enumeration
and by a separate eleven-pattern structural classification.

The earlier w02 source already asserted the exact value nine. This package
provides a compact independent certificate for that value and closes the
previous independent audit's upper-bound-only gap. It is an ordinary finite
proof and computation, with no claim of Lean or catalogue acceptance.

The related eleven-vertex graph G has cover cost eleven, as recorded in the
earlier independent audit. Thus the exact comparison is 9 = tau(F,4) <
tau(G,4) = 11, despite the added vertex having a strictly contained neighborhood.
