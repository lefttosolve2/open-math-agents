-- Adapted from lefttosolve2/open-math-agents#71153 (Apache-2.0); modified.
import OMAStatements.S_mo_245652
import Mathlib

open OMA.S_mo_245652

theorem OMA.solution : type_of% @OMA.S_mo_245652.main := by
  classical
  intro r N hr hN x hx
  obtain ⟨hmono, hb, hi⟩ := hx
  let D := Fin r → Fin (N+1)
  have hinj : Function.Injective (value (N := N) x) := by
    intro a b he
    have hrat : (fun j => ((a j).val : ℚ)) = fun j => ((b j).val : ℚ) := by
      apply hi.fintypeLinearCombination_injective
      simpa [Fintype.linearCombination_apply, Rat.smul_def, value] using he
    funext j
    apply Fin.ext
    exact_mod_cast congrFun hrat j
  let pairs := (Finset.univ : Finset (D × D)).filter fun p => p.1 ≠ p.2
  have hnPair : pairs.Nonempty := by
    let a : D := fun _ => ⟨0, by omega⟩
    let b : D := fun _ => ⟨1, by omega⟩
    refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro he
    have hh := congrArg Fin.val (congrFun he ⟨0, by omega⟩)
    simp [a,b] at hh
  let gap : D × D → ℝ := fun p => |value x p.1 - value x p.2|
  obtain ⟨⟨a,b⟩, hab', hmin⟩ := pairs.exists_min_image gap hnPair
  have hab : a ≠ b := (Finset.mem_filter.mp hab').2
  let δ := |value x a - value x b|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hab))
  have hl : IsLeast (Gaps N x) δ := by
    refine ⟨⟨a,b,hab,rfl⟩, ?_⟩
    rintro z ⟨u,v,hu,rfl⟩
    exact hmin (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  refine ⟨δ, hδ, hl, ?_, ?_⟩
  · let s := Finset.univ.image (value (N := N) x)
    have hcard : s.card = (N+1)^r := by simp [s, Finset.card_image_of_injective _ hinj]
    let g := s.orderEmbOfFin hcard
    have pre (k : Fin ((N+1)^r)) : ∃ a : D, value x a = g k := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hcard k)
      exact ⟨a, ha⟩
    have step (j k : Fin ((N+1)^r)) (hjk : j < k) : δ ≤ g k - g j := by
      obtain ⟨u,hu⟩ := pre k
      obtain ⟨v,hv⟩ := pre j
      have hgt := g.strictMono hjk
      have huv : u ≠ v := by rintro rfl; linarith
      have h := hl.2 (show |value x u - value x v| ∈ Gaps N x from ⟨u,v,huv,rfl⟩)
      simpa [hu,hv,abs_of_nonneg (sub_nonneg.mpr hgt.le)] using h
    have ge (j : ℕ) (hj : j < (N+1)^r) : (j:ℝ)*δ ≤ g ⟨j,hj⟩ := by
      induction j with
      | zero =>
        obtain ⟨u,hu⟩ := pre ⟨0,hj⟩
        rw [← hu, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hb i).1.le
      | succ j ih =>
        have hp : j < (N+1)^r := by omega
        have hs := step ⟨j,hp⟩ ⟨j+1,hj⟩ (by exact_mod_cast Nat.lt_succ_self j)
        have h := ih hp
        push_cast
        linarith
    have hpos : 0 < (N+1)^r := by positivity
    let k : Fin ((N+1)^r) := ⟨(N+1)^r-1, by omega⟩
    obtain ⟨u,hu⟩ := pre k
    apply (ge _ k.isLt).trans
    change g k ≤ _
    rw [← hu, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (hb i).1.le
    exact_mod_cast Nat.le_of_lt_succ (u i).isLt
  · let j : Fin r := ⟨r-1, by omega⟩
    have hj : ∀ i : Fin r, i ≤ j := by intro i; change i.val ≤ r-1; omega
    let t := (1 + x j) / (2 * x j)
    have ht : 1 < t := (one_lt_div (mul_pos (by norm_num) (hb j).1)).mpr (by linarith [(hb j).2])
    have ht0 : 0 < t := by linarith
    have hlast : t * x j < 1 := by
      dsimp [t]
      field_simp [ne_of_gt (hb j).1]
      linarith [(hb j).2]
    let y := fun i => t * x i
    have hy : Admissible y := by
      refine ⟨fun i k hik => mul_lt_mul_of_pos_left (hmono hik) ht0,
        fun i => ⟨mul_pos ht0 (hb i).1, ?_⟩, ?_⟩
      · exact (mul_le_mul_of_nonneg_left (hmono.monotone (hj i)) ht0.le).trans_lt hlast
      · apply Fintype.linearIndependent_iff.mpr
        intro f hf
        apply Fintype.linearIndependent_iff.mp hi f
        have he : ∑ i, f i • y i = t * ∑ i, f i • x i := by
          simp only [Rat.smul_def, y, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        exact (mul_eq_zero.mp (he.symm.trans hf)).resolve_left ht0.ne'
    have scale (u : D) : value y u = t * value x u := by
      simp only [value, y, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    refine ⟨y, hy, t*δ, ⟨⟨a,b,hab, ?_⟩, ?_⟩, ?_⟩
    · simp [scale, δ, ← mul_sub, abs_mul, abs_of_pos ht0]
    · rintro z ⟨u,v,hu,rfl⟩
      rw [scale, scale, ← mul_sub, abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_left (hl.2 ⟨u,v,hu,rfl⟩) ht0.le
    · nlinarith
