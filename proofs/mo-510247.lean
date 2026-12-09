import OMAStatements.S_mo_510247

open OMA.S_mo_510247
open scoped BigOperators
open Filter

namespace OMA.P_mo_510247

variable {G M : Type} [Group G] [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]

lemma contSnoc [TopologicalSpace G] {X : Type} [TopologicalSpace X] {n : ℕ}
    {a : X → Fin n → G} {b : X → G} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => Fin.snoc (α := fun _ => G) (a x) (b x)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa only [Fin.snoc_last] using hb
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using (continuous_apply k).comp ha

lemma tailSnoc {n : ℕ} (g : Fin (n+1) → G) (x : G) :
    (fun i : Fin (n+1) => Fin.snoc (α := fun _ => G) g x i.succ) =
      Fin.snoc (α := fun _ => G) (fun i : Fin n => g i.succ) x := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp
  · have hi : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    simp only [hi, Fin.snoc_castSucc]

lemma contractLast {n : ℕ} (g : Fin n → G) (x : G) :
    Fin.contractNth (Fin.last n) (· * ·) (Fin.snoc g x) = g := by
  funext i
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using i.isLt), Fin.snoc_castSucc]

lemma contractSnoc {n : ℕ} (g : Fin (n+1) → G) (x : G) (j : Fin (n+1)) :
    Fin.contractNth j.castSucc (· * ·) (Fin.snoc g x) =
      Fin.snoc (Fin.contractNth j (· * ·) g)
        (if j = Fin.last n then g (Fin.last n) * x else x) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · by_cases hj : j = Fin.last n
    · subst j
      rw [Fin.contractNth_apply_of_eq _ _ _ _ (by rfl)]
      simp
    · have hj' : (j : ℕ) < n := by
        have h := j.isLt
        have hne : (j : ℕ) ≠ n := fun hh => hj (Fin.ext hh)
        omega
      rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hj')]
      simp [hj]
  · have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simp only [Fin.snoc_castSucc, Fin.contractNth, Fin.val_castSucc, hi]

lemma dRat {n : ℕ} (f : (Fin n → G) → M) (g : Fin (n+1) → G) :
    dcoch n f g = g 0 • f (fun i => g i.succ) +
      ∑ j : Fin (n+1), ((-1 : ℚ) ^ ((j : ℕ)+1)) • f (Fin.contractNth j (· * ·) g) := by
  simp only [dcoch, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma dScale {n : ℕ} (c : ℚ) (f : (Fin n → G) → M) (g : Fin (n+1) → G) :
    dcoch n (fun x => c • f x) g = c • dcoch n f g := by
  rw [dRat, dRat, smul_add, Finset.smul_sum, smul_comm (g 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

end OMA.P_mo_510247

open OMA.P_mo_510247

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_510247.main := by
  classical
  intro G _ _ _ _ _ M _ _ _ hstab n f hf hz
  let A := (Fin n → G) × G
  let p : A × G → Fin (n+1) → G := fun a => Fin.snoc a.1.1 (a.1.2 * a.2)
  let q : A × G → Fin (n+1) → G := fun a => Fin.snoc a.1.1 a.1.2
  have hp : Continuous p := contSnoc (continuous_fst.comp continuous_fst)
    ((continuous_snd.comp continuous_fst).mul continuous_snd)
  have hq : Continuous q := contSnoc (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst)
  let W : Set (A × G) := {a | f (p a) = f (q a)}
  have hW : IsOpen W := ( (hf.comp_continuous hp).prodMk (hf.comp_continuous hq))
    {m : M × M | m.1 = m.2}
  have hsub : (Set.univ : Set A) ×ˢ ({1} : Set G) ⊆ W := by
    rintro ⟨a,b⟩ hab
    have hb : b = 1 := hab.2
    simp [W, p, q, hb]
  obtain ⟨u,v,hu,hv,hu',hv',huv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv (hv' rfl)
  have hinv (g : Fin n → G) (x y : G) (hy : y ∈ H) :
      f (Fin.snoc g (x*y)) = f (Fin.snoc g x) :=
    huv (show ((g,x),y) ∈ u ×ˢ v from ⟨hu' (Set.mem_univ _), hH hy⟩)
  let Q := G ⧸ H.toSubgroup
  letI : Finite Q := Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen'
  letI : Fintype Q := Fintype.ofFinite Q
  let r : Q → G := Quotient.out
  let F : (Fin n → G) → M := fun g => ∑ t : Q, f (Fin.snoc g (r t))
  have heq (g : Fin n → G) (x y : G) (hxy : (x : Q) = (y : Q)) :
      f (Fin.snoc g x) = f (Fin.snoc g y) := by
    have hh : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hxy.symm
    simpa using hinv g y (y⁻¹ * x) hh
  have havg (g : Fin n → G) (a : G) :
      (∑ t : Q, f (Fin.snoc g (a * r t))) = F g := by
    calc
      _ = ∑ t : Q, f (Fin.snoc g (r ((a : Q) * t))) := by
        apply Finset.sum_congr rfl
        intro t _
        apply heq
        rw [QuotientGroup.mk_mul]
        have hout (v : Q) : (r v : Q) = v := Quotient.out_eq v
        rw [hout, hout]
      _ = F g := Equiv.sum_comp (Equiv.mulLeft (a : Q)) (fun t => f (Fin.snoc g (r t)))
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).2
    intro g
    have hloc (t : Q) : IsLocallyConstant (fun g : Fin n → G => f (Fin.snoc g (r t))) :=
      hf.comp_continuous (contSnoc continuous_id continuous_const)
    filter_upwards [Filter.eventually_all.2 (fun t => (hloc t).eventually_eq g)] with y hy
    exact Finset.sum_congr rfl (fun t _ => hy t)
  let c : ℚ := -((-1 : ℚ) ^ (n+2) * (Fintype.card Q : ℚ))
  have hc : c ≠ 0 := by
    dsimp [c]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Fintype.card_ne_zero))
  have hdf (g : Fin (n+1) → G) : dcoch n F g = c • f g := by
    have hsum : (∑ t : Q, dcoch (n+1) f (Fin.snoc g (r t))) = 0 := by simp [hz]
    have hd (t : Q) : dcoch (n+1) f (Fin.snoc g (r t)) =
        g 0 • f (Fin.snoc (fun i : Fin n => g i.succ) (r t)) +
        (∑ j : Fin (n+1), ((-1 : ℚ) ^ ((j : ℕ)+1)) •
          f (Fin.snoc (Fin.contractNth j (· * ·) g)
            (if j = Fin.last n then g (Fin.last n) * r t else r t))) +
        ((-1 : ℚ) ^ (n+2)) • f g := by
      rw [dRat, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_apply_zero, tailSnoc, Fin.val_castSucc, Fin.val_last,
        contractLast, contractSnoc, add_assoc]
    simp_rw [hd, Finset.sum_add_distrib, ← Finset.smul_sum] at hsum
    rw [Finset.sum_comm (s := (Finset.univ : Finset Q))
      (t := (Finset.univ : Finset (Fin (n+1))))] at hsum
    simp_rw [← Finset.smul_sum] at hsum
    have hterm (j : Fin (n+1)) :
        (∑ t : Q, f (Fin.snoc (Fin.contractNth j (· * ·) g)
          (if j = Fin.last n then g (Fin.last n) * r t else r t))) =
          F (Fin.contractNth j (· * ·) g) := by
      split_ifs
      · exact havg _ _
      · rfl
    rw [dRat]
    simp only [hterm, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at hsum
    change g 0 • F _ + (∑ j : Fin (n+1), ((-1 : ℚ) ^ ((j : ℕ)+1)) •
      F (Fin.contractNth j (· * ·) g)) + _ = 0 at hsum
    dsimp [c]
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hsum
  refine ⟨fun g => c⁻¹ • F g, hF.comp (fun x => c⁻¹ • x), ?_⟩
  funext g
  rw [dScale, hdf, smul_smul, inv_mul_cancel₀ hc, one_smul]
