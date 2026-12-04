import OMAStatements.S_mo_331815

namespace OMA.X_mo_331815
open OMA.S_mo_331815

theorem mem_radius (m : ℕ) (a : ℤ) : a ∈ radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
  rw [← Nat.le_sqrt']
  simp only [radiusCoords, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    change (i : ℤ) - m.sqrt = a at h
    omega
  · intro h
    refine ⟨(a + m.sqrt).toNat, by omega, ?_⟩
    change ((a + m.sqrt).toNat : ℤ) - m.sqrt = a
    omega

def e (n m : ℕ) : latticeBall (n + 1) m ≃
    Σ a : (radiusCoords m), latticeBall n (m - a.1.natAbs ^ 2) where
  toFun x := ⟨⟨x.1 0, by
      rw [mem_radius]; have := x.2; rw [Fin.sum_univ_succ] at this; omega⟩,
    ⟨Fin.tail x.1, by
      have := x.2; rw [Fin.sum_univ_succ] at this; simp only [Fin.tail]; omega⟩⟩
  invFun y := ⟨Fin.cons y.1.1 y.2.1, by
      have h1 := y.2.2; have h2 := (mem_radius _ _).1 y.1.2
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
  left_inv x := by
    apply Subtype.ext; simp
  right_inv y := by
    rcases y with ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
    rfl

theorem fin_card : ∀ n m : ℕ, Finite (latticeBall n m) ∧ Nat.card (latticeBall n m) = ballCount n m := by
  intro n
  induction n with
  | zero =>
    intro m
    have : Unique (latticeBall 0 m) := ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x => Subtype.ext (funext fun i => i.elim0)⟩
    exact ⟨inferInstance, by simp [ballCount]⟩
  | succ n ih =>
    intro m
    have hf : ∀ a : (radiusCoords m), Finite (latticeBall n (m - a.1.natAbs ^ 2)) := fun a => (ih _).1
    refine ⟨Finite.of_equiv _ (e n m).symm, ?_⟩
    rw [Nat.card_congr (e n m), Nat.card_sigma, ballCount]
    rw [← Finset.sum_coe_sort (radiusCoords m)]
    exact Finset.sum_congr rfl fun a _ => (ih _).2

end OMA.X_mo_331815

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  intro n m
  obtain ⟨h1, h2⟩ := OMA.X_mo_331815.fin_card n m
  exact ⟨⟨Fintype.ofFinite _⟩, h2⟩
