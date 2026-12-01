import OMAStatements.S_mo_358902

open OMA.S_mo_358902

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_358902.main := by
  classical
  intro V F _ _ _ G fbase cycle _ hgen
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  constructor
  · intro h f
    exact h _ (cycle f)
  · intro h u w
    let ord := Fintype.equivFin V
    let wt (a b : V) : ZMod 2 := if ord a < ord b then 1 else 0
    let L : (V → V → ℤ) →+ ZMod 2 :=
      { toFun := fun c => ∑ a : V, ∑ b : V, (c a b : ZMod 2)*wt a b
        map_zero' := by simp
        map_add' := by
          intro x y
          simp [Int.cast_add, add_mul, Finset.sum_add_distrib] }
    have hLedge (a b : V) (hne : a ≠ b) : L (edgeChain a b) = 1 := by
      have hsep (a b : V) :
          (∑ x : V, ∑ y : V, Int.cast (R := ZMod 2) (if x = a ∧ y = b then 1 else 0) * wt x y) =
            wt a b := by
        simp [ite_and, apply_ite, ite_mul]
      change (∑ x : V, ∑ y : V, (edgeChain a b x y : ZMod 2)*wt x y) = 1
      simp only [edgeChain, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsep a b, hsep b a]
      rcases lt_or_gt_of_ne (ord.injective.ne hne) with hab | hba
      · simp [wt, hab, not_lt_of_gt hab]
      · have h : (0 : ZMod 2) - 1 = 1 := by decide +kernel
        simpa only [wt, if_neg (not_lt_of_gt hba), if_pos hba] using h
    have hLwalk {a b : V} (p : G.Walk a b) : L (walkChain p) = (p.length : ZMod 2) := by
      induction p with
      | nil => exact map_zero L
      | @cons a m b hab p ih =>
        have he : walkChain (.cons hab p) = edgeChain a m + walkChain p := rfl
        rw [he, map_add, hLedge a m hab.ne, ih, SimpleGraph.Walk.length_cons]
        push_cast
        ring
    have hbd {a b : V} (p : G.Walk a b) (v : V) :
        bdry1 (walkChain p) v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
      induction p with
      | nil => simp [bdry1,walkChain]
      | @cons a m b hab p ih =>
        change (∑ x : V, (edgeChain a m x v + walkChain p x v)) = _
        rw [Finset.sum_add_distrib]
        change (∑ x : V, edgeChain a m x v) + bdry1 (walkChain p) v = _
        rw [ih]
        simp [edgeChain, ite_and, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        <;> ring
    have hchain {a b : V} (p : G.Walk a b) : IsOneChain G (walkChain p) := by
      induction p with
      | nil => simp [IsOneChain,walkChain]
      | @cons a m b hab p ih =>
        refine ⟨?_,?_⟩
        · intro x y hxy
          have h₁ : ¬ (x = a ∧ y = m) := by
            rintro ⟨rfl,rfl⟩
            exact hxy hab
          have h₂ : ¬ (x = m ∧ y = a) := by
            rintro ⟨rfl,rfl⟩
            exact hxy hab.symm
          simp [walkChain, edgeChain, h₁,h₂,ih.1 x y hxy]
        · intro x y
          change edgeChain a m x y + walkChain p x y =
            -(edgeChain a m y x + walkChain p y x)
          rw [ih.2 x y]
          have h₁ : (y = a ∧ x = m) ↔ (x = m ∧ y = a) := and_comm
          have h₂ : (y = m ∧ x = a) ↔ (x = a ∧ y = m) := and_comm
          simp only [edgeChain, h₁, h₂]
          ring
    obtain ⟨α,hα⟩ := hgen (walkChain w) (hchain w) (fun v => by rw [hbd]; exact sub_self _)
    have hw : walkChain w = ∑ f : F, α f • walkChain (cycle f) := by
      funext x y
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [hα x y]
      apply Finset.sum_congr rfl
      intro f _
      change α f * walkChain (cycle f) x y = α f • walkChain (cycle f) x y
      exact (zsmul_eq_mul _ _).symm
    have he : L (walkChain w) = 0 := by
      rw [hw, map_sum]
      apply Finset.sum_eq_zero
      intro f _
      rw [map_zsmul, hLwalk]
      have hzero : ((cycle f).length : ZMod 2) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr (h f).two_dvd
      simp [hzero]
    apply even_iff_two_dvd.mpr
    exact (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp ((hLwalk w).symm.trans he)
