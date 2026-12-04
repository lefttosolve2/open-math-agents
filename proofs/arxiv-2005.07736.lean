import OMAStatements.S_arxiv_2005_07736

open Matrix OMA.S_arxiv_2005_07736

namespace OMA.X_arxiv_2005_07736

private theorem unipotent_pow (p k : ℕ) (hp : p.Prime)
    (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : (A-1)^k = 0) (hk : k ≤ p) :
    (A ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let h : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix
  change h (A ^ p) = 1
  rw [map_pow]
  have he : h A = 1 + (h A - 1) := by abel
  conv_lhs => rw [he]
  rw [add_pow_char_of_commute (p := p) (Commute.one_left _), one_pow]
  have hn : (h A - 1)^k = 0 := by
    simpa only [map_pow,map_sub,map_one,map_zero] using congrArg h hA
  have hzero : (h A - 1)^p = 0 := by
    calc
      _ = (h A - 1)^(k + (p-k)) :=
        congrArg (fun n : ℕ => (h A - 1)^n) (Nat.add_sub_of_le hk).symm
      _ = _ := by rw [pow_add,hn,zero_mul]
  rw [hzero, add_zero]

end OMA.X_arxiv_2005_07736

open OMA.X_arxiv_2005_07736

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h₂ h₃
    exact unipotent_pow p 4 hp M0 (by decide) (by have := hp.two_le; omega)
  · decide
  · decide
  · intro p hp
    exact unipotent_pow p 2 hp M1 (by decide) hp.two_le
