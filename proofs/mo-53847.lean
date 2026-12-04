import OMAStatements.S_mo_53847

namespace OMA.P_mo_53847

open OMA.S_mo_53847
open Cardinal

universe u

private lemma card_continuous_le_continuum {T : Type u} [MetricSpace T]
    [TopologicalSpace.SeparableSpace T] :
    #C(T, T) ≤ Cardinal.continuum.{u} := by
  by_cases hT : IsEmpty T
  · have : Subsingleton C(T, T) := ⟨fun f g => by ext x; exact hT.elim x⟩
    exact (Cardinal.le_one_iff_subsingleton.mpr this).trans
      (le_of_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  · rw [not_isEmpty_iff] at hT
    rcases TopologicalSpace.exists_countable_dense T with ⟨D, hD_cnt, hD_dense⟩
    have hD_card : #D ≤ Cardinal.aleph0.{u} := @Cardinal.mk_le_aleph0 D hD_cnt.to_subtype
    have hT_le : #T ≤ Cardinal.continuum.{u} := by
      have hex : ∀ x : T, ∃ u : ℕ → D, Filter.Tendsto (fun n => (u n : T)) Filter.atTop (nhds x) := by
        intro x
        have hx : x ∈ closure D := by rw [hD_dense.closure_eq]; trivial
        rcases mem_closure_iff_seq_limit.mp hx with ⟨v, hvD, hvlim⟩
        exact ⟨fun n => ⟨v n, hvD n⟩, hvlim⟩
      choose seq hseq using hex
      have hinj : Function.Injective seq := by
        intro x y hxy
        have hx := hseq x
        have hy := hseq y
        rw [hxy] at hx
        exact tendsto_nhds_unique hx hy
      have hinj' : Function.Injective (fun x : T => fun n : ULift.{u} ℕ => seq x n.down) := by
        intro x y hxy
        apply hinj
        funext n
        exact congrFun hxy (ULift.up n)
      calc #T ≤ #(ULift.{u} ℕ → D) := Cardinal.mk_le_of_injective hinj'
        _ = (#D) ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow]; simp only [Cardinal.lift_id]
        _ = (#D) ^ Cardinal.aleph0.{u} := by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ ≤ Cardinal.aleph0.{u} ^ Cardinal.aleph0.{u} := Cardinal.power_le_power_right hD_card
        _ = Cardinal.continuum.{u} := Cardinal.aleph0_power_aleph0
    have hres_inj : Function.Injective (fun (f : C(T, T)) (d : D) => f d.val) := by
      intro f g hfg
      ext x
      have heq : Set.EqOn f g D := fun d hd => congrFun hfg ⟨d, hd⟩
      exact congrFun (Continuous.ext_on hD_dense f.continuous g.continuous heq) x
    have hc_ne : Cardinal.continuum.{u} ≠ 0 :=
      ne_of_gt (zero_lt_one.trans (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
    calc #C(T, T) ≤ #(D → T) := Cardinal.mk_le_of_injective hres_inj
      _ = (#T) ^ (#D) := by rw [Cardinal.mk_arrow]; simp only [Cardinal.lift_id]
      _ ≤ Cardinal.continuum.{u} ^ (#D) := Cardinal.power_le_power_right hT_le
      _ ≤ Cardinal.continuum.{u} ^ Cardinal.aleph0.{u} := Cardinal.power_le_power_left hc_ne hD_card
      _ = Cardinal.continuum.{u} := Cardinal.continuum_power_aleph0

theorem solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ r V ⟨F, hFinj, _, _⟩
    have hle : Cardinal.lift #(Set (ℕ → ℝ)) ≤ #C(T, T) := by
      have h := Cardinal.lift_mk_le'.mpr ⟨⟨F, hFinj⟩⟩
      simpa using h
    have hC : #C(T, T) ≤ Cardinal.continuum := card_continuous_le_continuum
    have hS : #(ℕ → ℝ) = Cardinal.continuum.{0} := by
      rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_nat]
      simp only [Cardinal.lift_id]
      exact Cardinal.continuum_power_aleph0
    have hlt : Cardinal.continuum.{0} < #(Set (ℕ → ℝ)) := by
      rw [← hS, Cardinal.mk_set]
      exact Cardinal.cantor #(ℕ → ℝ)
    have hlt' : Cardinal.lift Cardinal.continuum.{0} < Cardinal.lift #(Set (ℕ → ℝ)) :=
      Cardinal.lift_lt.mpr hlt
    rw [Cardinal.lift_continuum] at hlt'
    exact not_lt_of_ge (hle.trans hC) hlt'
  · intro S _ _ _
    let r : UnitStar (WithOne S) := ⟨0, ⟨1, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
    refine ⟨r, rfl, ?_⟩
    let L (s : S) (v : WithOne S → ℝ) : WithOne S → ℝ :=
      fun b => ∑ a ∈ Finset.univ.filter (fun a : WithOne S => (s : WithOne S) * a = b), v a
    have hL_single : ∀ (s : S) (a : WithOne S) (t : ℝ),
        L s (Pi.single a t) = Pi.single ((s : WithOne S) * a) t := by
      intro s a t
      ext b
      simp only [L, Pi.single_apply]
      by_cases hb : b = (s : WithOne S) * a
      · subst hb
        rw [if_pos rfl, Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; simp at h
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxa : x ≠ a := by rintro rfl; exact hb hx.symm
        simp [hxa]
    have hL_cont : ∀ s : S, Continuous (L s) := fun s => by
      rw [continuous_pi_iff]
      intro b
      exact continuous_finsetSum _ fun a _ => continuous_apply a
    have hL_mem : ∀ (s : S) (v : UnitStar (WithOne S)), L s v.val ∈ UnitStar (WithOne S) := by
      rintro s ⟨v, a, t, ht, rfl⟩
      exact ⟨(s : WithOne S) * a, t, ht, hL_single s a t⟩
    let F : S → C(UnitStar (WithOne S), UnitStar (WithOne S)) := fun s =>
      ⟨fun v => ⟨L s v.val, hL_mem s v⟩,
        ((hL_cont s).comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨F, ?_, ?_, ?_⟩
    · intro s1 s2 hEq
      let v1 : UnitStar (WithOne S) := ⟨Pi.single (1 : WithOne S) 1,
        ⟨1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
      have h1 := congrArg (fun f : C(UnitStar (WithOne S), UnitStar (WithOne S)) => (f v1).val) hEq
      simp only [F, ContinuousMap.coe_mk, v1, hL_single, mul_one] at h1
      have hval := congrFun h1 (s1 : WithOne S)
      simp only [Pi.single_eq_same] at hval
      by_contra hne
      have hne' : (s1 : WithOne S) ≠ (s2 : WithOne S) := fun h => hne (WithOne.coe_inj.mp h)
      rw [Pi.single_eq_of_ne hne'] at hval
      exact one_ne_zero hval
    · intro s1 s2
      ext ⟨v, a, t, ht, rfl⟩ b
      simp only [F, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hL_single, WithOne.coe_mul,
        mul_assoc]
    · intro s
      constructor
      · apply Subtype.ext
        change L s 0 = 0
        ext b
        simp [L]
      · rintro ⟨v, hv_star⟩ hv_vert
        change StarVertex (L s v)
        rcases hv_vert with rfl | ⟨a, rfl⟩
        · left
          ext b; simp [L]
        · right
          exact ⟨(s : WithOne S) * a, hL_single s a 1⟩

end OMA.P_mo_53847

theorem OMA.solution : type_of% @OMA.S_mo_53847.main :=
  OMA.P_mo_53847.solution
