import OMAReductions.R_oeis_a270969_R1

-- Credit: @dogaozden

namespace OMA.A270969Aux

def repB (a b c n : ℕ) : Bool :=
  (List.range 5).any fun w => (List.range 18).any fun x => (List.range 13).any fun y =>
    (List.range 8).any fun z => w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 == n

theorem repB_spec (a b c n : ℕ) (h : repB a b c n = true) :
    ∃ w x y z : ℕ, w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = n := by
  simp only [repB, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨w, -, x, -, y, -, z, -, h⟩ := h
  exact ⟨w, x, y, z, h⟩

set_option maxRecDepth 100000 in
theorem key1 : ∀ n < 301, repB 1 2 11 n = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem key2 : ∀ n < 301, repB 1 2 12 n = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem key3 : ∀ n < 301, repB 1 2 13 n = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem key4 : ∀ n < 301, repB 2 3 5 n = true := by decide +kernel

end OMA.A270969Aux

open OMA.A270969Aux in
theorem OMA.solution : OMA.R_oeis_a270969_R1.H1 := by
  intro a b c habc n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at habc
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact repB_spec _ _ _ _ (key1 n (by omega))
  · exact repB_spec _ _ _ _ (key2 n (by omega))
  · exact repB_spec _ _ _ _ (key3 n (by omega))
  · exact repB_spec _ _ _ _ (key4 n (by omega))
