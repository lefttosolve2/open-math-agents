import OMAStatements.S_mo_355698

open OMA.S_mo_355698

namespace OMA.P_mo_355698

theorem periodic_of_iterate (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    f^[n] x ∈ Function.periodicPts f := by
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => f^[k.val] x) hlt
  have key : ∀ a b : ℕ, a < b → b ≤ n → f^[a] x = f^[b] x → f^[n] x ∈ Function.periodicPts f := by
    intro a b hab hb h
    have hp : Function.IsPeriodicPt f (b - a) (f^[a] x) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      exact h.symm
    have hp2 : Function.IsPeriodicPt f (b - a) (f^[n - a] (f^[a] x)) := hp.apply_iterate _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by lia)] at hp2
    exact Function.mk_mem_periodicPts (by lia) hp2
  rcases lt_or_gt_of_ne (fun e : a.val = b.val => hab (Fin.ext e)) with h1 | h1
  · exact key a b h1 (by lia) h
  · exact key b a h1 (by lia) h.symm

theorem iterate_of_periodic (n : ℕ) (f : Fin n → Fin n) (i : Fin n)
    (hi : i ∈ Function.periodicPts f) : ∃ x, f^[n] x = i := by
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts hi
  have hper := Function.isPeriodicPt_minimalPeriod f i
  set p := Function.minimalPeriod f i with hpdef
  have hnp : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  refine ⟨f^[p * n - n] i, ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnp]
  exact (hper.mul_const n).eq

theorem eqv_exists (n : ℕ) (f : Fin n → Fin n) (x y : Fin n)
    (h : Relation.EqvGen (fun a b => f a = b) x y) : ∃ k l, f^[k] x = f^[l] y := by
  induction h with
  | rel a b hab => exact ⟨1, 0, by simpa using hab⟩
  | refl a => exact ⟨0, 0, rfl⟩
  | symm a b _ ih =>
    obtain ⟨k, l, hkl⟩ := ih
    exact ⟨l, k, hkl.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨k, l, hkl⟩ := ih1
    obtain ⟨m, p, hmp⟩ := ih2
    refine ⟨k + m, l + p, ?_⟩
    calc f^[k + m] a = f^[m] (f^[k] a) := by rw [← Function.iterate_add_apply, add_comm]
      _ = f^[m] (f^[l] b) := by rw [hkl]
      _ = f^[l] (f^[m] b) := by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = f^[l] (f^[p] c) := by rw [hmp]
      _ = f^[l + p] c := by rw [Function.iterate_add_apply]

theorem orbit_of_conn (n : ℕ) (f : Fin n → Fin n)
    (hf : ∀ x y : Fin n, Relation.EqvGen (fun a b => f a = b) x y)
    (x y : Fin n) (hy : y ∈ Function.periodicPts f) :
    ∃ N, f^[N] x = y := by
  obtain ⟨k, l, hkl⟩ := eqv_exists n f x y (hf x y)
  have hq := Function.minimalPeriod_pos_of_mem_periodicPts hy
  have hper := Function.isPeriodicPt_minimalPeriod f y
  set q := Function.minimalPeriod f y
  have hl : l ≤ q * l := Nat.le_mul_of_pos_left l hq
  refine ⟨q * l - l + k, ?_⟩
  calc f^[q * l - l + k] x = f^[q * l - l] (f^[k] x) := by rw [Function.iterate_add_apply]
    _ = f^[q * l - l] (f^[l] y) := by rw [hkl]
    _ = f^[q * l] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl]
    _ = y := (hper.mul_const l).eq

theorem ncard_per (n : ℕ) (f : Fin n → Fin n)
    (hf : ∀ x y : Fin n, Relation.EqvGen (fun a b => f a = b) x y)
    (x : Fin n) (hx : x ∈ Function.periodicPts f) :
    (Function.periodicPts f).ncard = Function.minimalPeriod f x := by
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts hx
  set p := Function.minimalPeriod f x
  have hset : Function.periodicPts f = (fun k => f^[k] x) '' Set.Iio p := by
    ext y
    constructor
    · intro hy
      obtain ⟨N, hN⟩ := orbit_of_conn n f hf x y hy
      refine ⟨N % p, Nat.mod_lt _ hp, ?_⟩
      simp only
      rw [Function.iterate_mod_minimalPeriod_eq, hN]
    · rintro ⟨k, _, rfl⟩
      exact Function.mk_mem_periodicPts hp ((Function.isPeriodicPt_minimalPeriod f x).apply_iterate k)
  rw [hset, Set.InjOn.ncard_image (Function.iterate_injOn_Iio_minimalPeriod)]
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

theorem per_eq (n : ℕ) (f g : Fin n → Fin n)
    (hS : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j ≤ n →
      (Finset.univ.filter (fun x : Fin n => f^[j] x = i)).card =
      (Finset.univ.filter (fun x : Fin n => g^[j] x = i)).card)
    (x : Fin n) : Function.periodicPts f = Function.periodicPts g := by
  have hn : 1 ≤ n := by have := x.pos; lia
  have hchar : ∀ h : Fin n → Fin n, Function.periodicPts h =
      {i | 0 < (Finset.univ.filter (fun x : Fin n => h^[n] x = i)).card} := by
    intro h
    ext i
    simp only [Set.mem_ofPred_eq, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ,
      true_and]
    constructor
    · exact iterate_of_periodic n h i
    · rintro ⟨y, rfl⟩
      exact periodic_of_iterate n h y
  rw [hchar f, hchar g]
  ext i
  simp only [Set.mem_ofPred_eq]
  rw [hS i n hn le_rfl]

end OMA.P_mo_355698

open OMA.P_mo_355698 in
theorem OMA.solution : type_of% @OMA.S_mo_355698.main := by
  intro n f g hf hg hS x y hx hy
  have hxy : Function.periodicPts f = Function.periodicPts g := per_eq n f g hS x
  rw [← ncard_per n f hf x hx, ← ncard_per n g hg y hy, hxy]

