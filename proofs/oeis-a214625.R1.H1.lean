import OMAReductions.R_oeis_a214625_R1

-- OEIS A214625, with the Fermi–Dirac factorization and iteration formalized by @mradon1337. The finite reduction is from https://github.com/lefttosolve2/open-math-agents/blob/d0cb5da58e4a2919c374305d1736efc38cd285d1/reductions/oeis-a214625.R1.lean. LocalSymmetry observes that each reached fixed point persists and checks iteration 16 uniformly for every start from 2 through 100. OpenAI Codex, gpt-6.2-astra.
open OMA.S_oeis_a214625

private theorem bounded (n : Fin 101) : 2 ≤ n.val → fdCount (g^[16] n.val) = 1 := by
  revert n
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  intro n hn lo
  exact ⟨16, bounded ⟨n,by omega⟩ lo⟩
