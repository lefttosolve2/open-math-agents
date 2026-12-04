import Lake
open Lake DSL

-- Minimal project: openai/math Progressions library (Apache-2.0, OpenAI) + astra_k4 bridge.
package astra142 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  globs := #[.andSubmodules `OAI.Combinatorics.Progressions]

lean_lib Bridge where
