import OMAStatements.S_mo_331815
import Mathlib

open OMA.S_mo_331815
theorem OMA.mem_radius (m : ℕ) (a : ℤ) :
    a ∈ radiusCoords m ↔ a.natAbs ≤ m.sqrt := by
  simp only [radiusCoords, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor
  · rintro ⟨i, hi, hia⟩
    have h' : (i:ℤ) - m.sqrt = a := hia
    omega
  · intro h
    exact ⟨(a + m.sqrt).toNat, by omega, show ((a + m.sqrt).toNat : ℤ) - m.sqrt = a by omega⟩

theorem OMA.card_ball : ∀ n m : ℕ, Finite (latticeBall n m) ∧
    Nat.card (latticeBall n m) = ballCount n m := by
  intro n
  induction n with
  | zero =>
    intro m
    have : Unique (latticeBall 0 m) :=
      { default := ⟨fun i => i.elim0, by simp⟩
        uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
    exact ⟨inferInstance, by simp [ballCount]⟩
  | succ n ih =>
    intro m
    have hsplit : ∀ x : Fin (n + 1) → ℤ, (∑ i, (x i).natAbs ^ 2) =
        (x 0).natAbs ^ 2 + ∑ i : Fin n, (Fin.tail x i).natAbs ^ 2 :=
      fun x => Fin.sum_univ_succ _
    have h0 : ∀ x : latticeBall (n + 1) m,
        x.1 0 ∈ radiusCoords m := by
      intro x
      rw [OMA.mem_radius, Nat.le_sqrt']
      have := x.2; rw [hsplit] at this; omega
    have htail : ∀ x : latticeBall (n + 1) m,
        (∑ i : Fin n, (Fin.tail x.1 i).natAbs ^ 2) ≤ m - (x.1 0).natAbs ^ 2 := by
      intro x
      have := x.2; rw [hsplit] at this; omega
    have hcons : ∀ (a : {a : ℤ // a ∈ radiusCoords m})
        (y : latticeBall n (m - a.1.natAbs ^ 2)),
        (∑ i, ((Fin.cons a.1 y.1 : Fin (n + 1) → ℤ) i).natAbs ^ 2) ≤ m := by
      intro a y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have ha := (OMA.mem_radius m a.1).mp a.2
      have hs := Nat.sqrt_le' m
      have ha2 : a.1.natAbs ^ 2 ≤ m :=
        le_trans (Nat.pow_le_pow_left ha 2) hs
      have := y.2
      omega
    let e : latticeBall (n + 1) m ≃
        Σ a : {a : ℤ // a ∈ radiusCoords m},
          latticeBall n (m - a.1.natAbs ^ 2) :=
      { toFun := fun x => ⟨⟨x.1 0, h0 x⟩, ⟨Fin.tail x.1, htail x⟩⟩
        invFun := fun p => ⟨Fin.cons p.1.1 p.2.1, hcons p.1 p.2⟩
        left_inv := fun x => Subtype.ext (Fin.cons_self_tail x.1)
        right_inv := fun p => rfl }
    have hfin : ∀ a : {a : ℤ // a ∈ radiusCoords m},
        Finite (latticeBall n (m - a.1.natAbs ^ 2)) := fun a => (ih _).1
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [ballCount]
    rw [← Finset.sum_coe_sort (radiusCoords m)]
    exact Finset.sum_congr rfl (fun a _ => (ih _).2)

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  intro n m
  obtain ⟨hf, hc⟩ := OMA.card_ball n m
  exact ⟨⟨Fintype.ofFinite _⟩, hc⟩
