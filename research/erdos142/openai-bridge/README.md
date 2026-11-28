# Erdős #142 (variants.lower): r_k(N) = o(N / log N) for every k > 1

Machine-checked in Lean 4 on 2026-11-28. The heart of the proof is OpenAI's theorem
`OAI.Erdos3.manuscriptQuantitativeDensityTheorem` from openai/math, "Quasipolynomial Bounds for Arithmetic Progressions",
used unmodified at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Combinatorics/Progressions, Apache-2.0).
The files here are the bridge from that theorem to the formal-conjectures statement.

## Files
- Bridge/FCStatement.lean: formal-conjectures definitions (IsAPOfLengthWith, IsAPOfLength, IsAPOfLengthFree, maxCard, r), copied verbatim from google-deepmind/formal-conjectures commit 9097e2f, Erdős 142.
- Bridge/Analytic.lean: r ≤ OAI extremalNumber, and OAI's bound C·N·exp(−c(log log N)^{1+η}) implies o(N/log N).
- Bridge/Erdos142Lower.lean: `Erdos142.erdos_142.variants.lower : ∀ k, 1 < k → (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)`. The statement text is identical to formal-conjectures 9097e2f lines 50–51. Also proves `lower_four_le` (k ≥ 4).
- scratch/NodeH1.lean: proof of the Left to Solve node Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1 (its H1 is copied byte-for-byte from the merged reduction on main @12e4e33).
- scratch/NodeH1_fromQDB.lean: the same H1, assuming OpenAI's density bound (imports only OAI's Model.lean).

## Build
Toolchain: Lean 4.34.1, Mathlib d13f23b (see lean-toolchain and lake-manifest.json).
1. Copy openai/math @3344da5 `lean/OAI/Combinatorics/Progressions` into `OAI/Combinatorics/Progressions/` next to these files.
2. `lake exe cache get`, then `lake build OAI.Combinatorics.Progressions.Results.Conclusions Bridge.Analytic`. That is about 13,000 modules. One module, Linear.ControlledProjectionUniformBudget, needs about 9 GB of RAM, so build it alone if memory is tight.
3. `lake env lean Bridge/Erdos142Lower.lean` and `lake env lean scratch/NodeH1.lean`.

## Result
`#print axioms` for variants.lower, lower_four_le, the node's H1_proof and OAI's manuscriptQuantitativeDensityTheorem gives exactly [propext, Classical.choice, Quot.sound]. There is no sorry.

Caveats: this uses Lean 4.34.1, not the contest checker's 4.33.1, and needs the whole OAI library (about 27 MB of declarations), so it is not a single-file submission.

Credit: OpenAI (openai/math) for the main theorem; formal-conjectures for the statement; the bridge was prepared by Thiago Campos's Math Research assistant.
