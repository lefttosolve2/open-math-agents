import OMAStatements.S_mo_504791

open Polynomial Finset
open AdicCompletion (eval eval_of of transitionMap pow_smul_top_le_ker_eval AdicCauchySequence)

namespace S

abbrev R := ℤ[X]
abbrev M := (ℕ → ℤ) × ℚ
abbrev V := ℕ →₀ M

def xM (k : ℕ) : Module.End ℤ M where
  toFun p := (fun i => if i < k then p.1 (i + 1) else 0, p.1 0)
  map_add' _ _ := Prod.ext (funext fun i => by dsimp; split_ifs <;> simp) (by simp)
  map_smul' _ _ := Prod.ext (funext fun i => by dsimp; split_ifs <;> simp) (by simp [zsmul_eq_mul])

noncomputable def xOp : Module.End ℤ V where
  toFun v := by
    classical
    exact Finsupp.onFinset v.support (fun k => xM k (v k))
      fun k h => Finsupp.mem_support_iff.mpr fun hv => h (by rw [hv, map_zero])
  map_add' u v := Finsupp.ext fun k => map_add (xM k) (u k) (v k)
  map_smul' r v := Finsupp.ext fun k => map_smul (xM k) r (v k)

noncomputable instance : Module R V := Module.compHom V (aeval xOp).toRingHom

lemma x_smul (v : V) (k : ℕ) : ((X : R) • v) k = xM k (v k) := by
  change (aeval xOp X v) k = _; rw [aeval_X]; rfl

lemma x_pow (n : ℕ) (v : V) (k : ℕ) : ((X ^ n : R) • v) k = (xM k ^ n) (v k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, x_smul, ih, pow_succ']; rfl

lemma xM_fst (k n i : ℕ) (p : M) :
    ((xM k ^ (n + 1)) p).1 i = if i + n < k then p.1 (i + n + 1) else 0 := by
  induction n generalizing i with
  | zero => simp [xM]
  | succ n ih =>
    rw [pow_succ']; change (if i < k then ((xM k ^ (n + 1)) p).1 (i + 1) else 0) = _
    rw [ih]; split_ifs <;> first | exact congrArg p.1 (by omega) | rfl | omega

lemma xM_snd (k n : ℕ) (p : M) :
    ((xM k ^ (n + 1)) p).2 = if n ≤ k then (p.1 n : ℚ) else 0 := by
  cases n with
  | zero => simp [xM]
  | succ n =>
    rw [pow_succ']; change (((xM k ^ (n + 1)) p).1 0 : ℚ) = _
    rw [xM_fst]; simp only [Nat.zero_add]; split_ifs <;> first | rfl | omega

noncomputable def e (k : ℕ) : V := Finsupp.single k (Pi.single k 1, 0)

lemma x_pow_e (k : ℕ) : (X ^ (k + 1) : R) • e k = Finsupp.single k (0, 1) := by
  refine Finsupp.ext fun j => ?_; rw [x_pow]
  by_cases h : j = k
  · subst h; exact Prod.ext (funext fun i => by simp [e, xM_fst]) (by simp [e, xM_snd])
  · simp [e, Ne.symm h]

noncomputable abbrev I : Ideal R := Ideal.span {X}
noncomputable abbrev J : Ideal R := Ideal.span {2}
abbrev C := AdicCompletion I V
abbrev D := AdicCompletion J C
noncomputable abbrev Q (n : ℕ) : Submodule R V := I ^ n • ⊤

lemma mem_pow {W : Type} [AddCommGroup W] [Module R W] {a : R} {n : ℕ} {w : W}
    (hw : w ∈ Ideal.span {a} ^ n • (⊤ : Submodule R W)) : ∃ u : W, a ^ n • u = w := by
  rw [Ideal.span_singleton_pow] at hw
  refine Submodule.smul_induction_on hw (fun r hr u _ => ?_)
    (fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by rw [smul_add, hu, hv]⟩)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨c • u, by rw [← mul_smul]⟩

lemma pow_mem {W : Type} [AddCommGroup W] [Module R W] {K : Ideal R} {a : R}
    (ha : a ∈ K) (n : ℕ) (u : W) : a ^ n • u ∈ K ^ n • (⊤ : Submodule R W) :=
  Submodule.smul_mem_smul (Ideal.pow_mem_pow ha n) Submodule.mem_top

noncomputable def fp (m n : ℕ) : V := ∑ j ∈ range n, (X : R) ^ (j + 1) • e (m + j)

noncomputable def pseq (m : ℕ) : AdicCauchySequence I V :=
  AdicCauchySequence.mk I V (fp m) fun n => by
    apply SModEq.symm; apply SModEq.sub_mem.mpr
    simp only [fp, sum_range_succ, add_sub_cancel_left, pow_succ, mul_smul]
    exact pow_mem (Ideal.subset_span (Set.mem_singleton X)) n _

noncomputable def tail (m : ℕ) : C := AdicCompletion.mk I V (pseq m)

lemma tail_join (m : ℕ) : tail 0 = of I V (fp 0 m) + (X ^ m : R) • tail m := by
  refine AdicCompletion.ext fun n => ?_
  change eval I V n (tail 0) = eval I V n (of I V (fp 0 m) + (X ^ m : R) • tail m)
  rw [map_add, map_smul, eval_of]
  change (Q n).mkQ (fp 0 n) = (Q n).mkQ (fp 0 m) + (X ^ m : R) • (Q n).mkQ (fp m n)
  rw [← map_smul, ← map_add, show fp 0 m + (X ^ m : R) • fp m n = fp 0 (m + n) by
    simp only [fp, Nat.zero_add, sum_range_add, smul_sum, smul_smul, ← pow_add, add_assoc]]
  exact (AdicCauchySequence.mk_eq_mk (by omega) (pseq 0)).symm

lemma fp_zero (m : ℕ) : fp 0 m = ∑ k ∈ range m, Finsupp.single k (0, 1) := by
  simp [fp, x_pow_e]

lemma prefix_vanishes (m : ℕ) : of J C (of I V (fp 0 m)) = 0 := by
  refine AdicCompletion.ext fun n => ?_
  change eval J C n (of J C (of I V (fp 0 m))) = 0
  rw [eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hdiv : (2 : R) ^ n • ∑ k ∈ range m, Finsupp.single k ((0 : ℕ → ℤ), (2⁻¹ : ℚ) ^ n) =
      fp 0 m := by
    rw [fp_zero, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, two_smul, ← Finsupp.single_add, Prod.mk_add_mk, add_zero,
        show (2⁻¹ : ℚ) ^ (n + 1) + (2⁻¹ : ℚ) ^ (n + 1) = (2⁻¹ : ℚ) ^ n by rw [pow_succ]; ring]
      exact ih
  rw [← hdiv, map_smul]
  exact pow_mem (Ideal.subset_span (Set.mem_singleton (2 : R))) n _

lemma witness_ne_zero : of J C (tail 0) ≠ 0 := by
  intro h
  have h1 : tail 0 ∈ J ^ 1 • (⊤ : Submodule R C) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← eval_of J C 1]
    exact congrArg (eval J C 1) h
  obtain ⟨w, hw⟩ := mem_pow h1
  rw [pow_one] at hw
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective (Q 1) (eval I V 1 w)
  let k := v.support.sup id + 1
  have hvk : v k = 0 := Finsupp.notMem_support_iff.mp fun hm =>
    Nat.not_succ_le_self _ (le_sup (f := id) hm)
  obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective (Q (k + 2)) (eval I V (k + 2) w)
  have htr : w' - v ∈ Q 1 := (Submodule.Quotient.eq _).mp <| by
    rw [hv]
    change transitionMap I V (by omega : 1 ≤ k + 2) (Submodule.Quotient.mk w') = w.1 1
    rw [hw']; exact w.2 (by omega : 1 ≤ k + 2)
  obtain ⟨u', hu'⟩ := mem_pow htr
  rw [pow_one] at hu'
  have h2 : (2 : R) • w' - fp 0 (k + 2) ∈ Q (k + 2) := (Submodule.Quotient.eq _).mp <| by
    rw [Submodule.Quotient.mk_smul, hw', ← map_smul, hw]; rfl
  obtain ⟨z, hz⟩ := mem_pow h2
  have hc := congrArg (fun a : V => (a k).2) hz
  have h2w' : (2 : R) • w' = (v + (X : R) • u') + (v + (X : R) • u') := by
    rw [eq_add_of_sub_eq' hu'.symm, two_smul]
  have hfpk : (fp 0 (k + 2) k).2 = 1 := by
    simp [fp_zero, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h2w', x_pow, xM_snd] at hc
  simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte, Finsupp.sub_apply, Prod.snd_sub,
    Finsupp.add_apply, Prod.snd_add, hvk, x_smul, xM, LinearMap.coe_mk, AddHom.coe_mk,
    zero_add, hfpk] at hc
  have : (u' k).1 0 + (u' k).1 0 = 1 := by exact_mod_cast sub_eq_zero.mp hc.symm
  omega

lemma no_equiv : ¬ Nonempty (D ≃ₗ[R] AdicCompletion (I ⊔ J) V) := by
  rintro ⟨e⟩
  refine witness_ne_zero (e.injective ?_)
  rw [map_zero]
  refine AdicCompletion.ext fun n => ?_
  change eval (I ⊔ J) V n (e (of J C (tail 0))) = 0
  have hdiv : (X ^ n : R) • e (of J C (tail n)) = e (of J C (tail 0)) := by
    rw [← map_smul]; congr 1
    rw [tail_join n, map_add, prefix_vanishes, zero_add, map_smul]
  rw [← hdiv]
  exact pow_smul_top_le_ker_eval (I ⊔ J) n
    (pow_mem (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton X))) n _)

end S

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504791.main) := by
  open S in
  rintro (hc | hp)
  · exact no_equiv <| (by rw [← Ideal.span_union]; congr 1; ext; simp [or_comm] :
      Ideal.span {a : R | a ∈ [X, 2]} = I ⊔ J) ▸ hc R [X, 2] (ModuleCat.of R V)
  · exact no_equiv (hp R I J (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _) V)
