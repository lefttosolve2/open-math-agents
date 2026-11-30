# One-line identification proof repair

The actual hosted run 46381042565, job 141721961633, checked the expanded
27-pair candidate at commit 01978705cab235cbedd38ae9f35361e260863d29 and
returned Lean exit 1. Its only compiler error was the dependent conditional
in the local `hq_y` identity of `identificationMap_adj`. After normalization
the condition was `True`; the restricted simplifier had not reduced it.

The repair replaces `simp only [q, identificationMap, dif_pos rfl]` with
`simp [q, identificationMap]`. This unfolds the same map, simplifies the
reflexive condition, selects the true branch, and reduces its subtype
projection. Reversing this single line reproduces the entire preceding
51,676-byte source exactly. No other source line, theorem statement,
independent guard, declaration list, driver, or workflow changes.

The author, an independent reviewer, and the controller reviewed this repair.
The complete candidate now has source SHA256
`92794f519daca340efd6fdbdd291167af3020db512c163a242d3c45ef387efac`
(51,658 bytes, Git blob `c776661ee5b313d3f13c711741d77755604aa716`).
Its unchanged guard SHA256 is
`4d634eeccd45b84ea8a9c1fd1707b0ad495db84ea398dd15ea88d09113db8053`.
The exact assembled compilation unit has SHA256
`1458c553a1e06eabb03d768613c4543f53b613ce916c19b59f6401f08b74f37f`
(72,042 bytes). The expected report set remains 27 source lemmas and 27 guards.

The previous failure archive was retrieved from the actual run, checked
against its authenticated SHA256, and all thirteen listed file hashes were
verified. Its source, guard, manifest, and assembled input agree exactly with
the preceding reviewed candidate. Selected permanent evidence is under
`research/controller-results/20261130/graph27-attempt-one/`.

This record is a proof-repair and input-identity review. It does not claim
that the repaired candidate has yet passed Lean. A new actual compiler run
and all 54 permitted-axiom reports remain required before acceptance.
