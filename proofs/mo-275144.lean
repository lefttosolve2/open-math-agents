import OMAStatements.S_mo_275144

namespace OMA.S_mo_275144.Aux
open BoundedContinuousFunction

/-- translation: (tr k x) m = x (m + k) -/
noncomputable def tr (k : ℤ) : BoundedSequences →L[ℂ] BoundedSequences :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨fun m : ℤ => m + k, continuous_of_discreteTopology⟩

@[simp] lemma tr_apply (k : ℤ) (x : BoundedSequences) (m : ℤ) : tr k x m = x (m + k) := rfl

lemma shift_apply (x : BoundedSequences) (m : ℤ) : bilateralShift x m = x (m - 1) := rfl

lemma norm_tr_le (k : ℤ) (x : BoundedSequences) : ‖tr k x‖ ≤ ‖x‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun m => ?_
  simpa using x.norm_coe_le_norm (m + k)

/-- operator from a functional -/
noncomputable def opOf (g : StrongDual ℂ BoundedSequences) : BoundedSequences →L[ℂ] BoundedSequences :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun n : ℤ => g (tr n x)) (‖g‖ * ‖x‖)
          (fun n => (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_tr_le _ _) (norm_nonneg _)))
      map_add' := by intro x y; ext n; simp
      map_smul' := by intro c x; ext n; simp }
    ‖g‖ (by
      intro x
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_ofNormedAddCommGroupDiscrete]
      exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_tr_le _ _) (norm_nonneg _)))

@[simp] lemma opOf_apply (g : StrongDual ℂ BoundedSequences) (x : BoundedSequences) (n : ℤ) :
    opOf g x n = g (tr n x) := rfl

lemma opOf_mem (g : StrongDual ℂ BoundedSequences) : opOf g ∈ shiftCommutant := by
  rw [shiftCommutant, Subalgebra.mem_centralizer_iff]
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  ext x n
  simp only [ContinuousLinearMap.mul_apply, opOf_apply, shift_apply]
  congr 1
  ext m
  simp [shift_apply]
  ring_nf


/-- bounded below property of translates -/
def BB (ζ : BoundedSequences) (c : ℝ) : Prop :=
  ∀ a : ℤ →₀ ℂ, c * (a.sum fun _ x => ‖x‖) ≤ ‖Finsupp.linearCombination ℂ (fun n => tr n ζ) a‖

lemma norm_le_fsum (a : ℤ →₀ ℂ) (n : ℤ) : ‖a n‖ ≤ a.sum fun _ x => ‖x‖ := by
  by_cases h : n ∈ a.support
  · exact Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _) h
  · rw [Finsupp.notMem_support_iff.1 h, norm_zero]
    exact Finset.sum_nonneg fun i _ => norm_nonneg _

lemma generic_of_BB {ζ : BoundedSequences} {c : ℝ} (hc : 0 < c) (h : BB ζ c)
    (η : BoundedSequences) : ∃ T ∈ shiftCommutant, T ζ = η := by
  set Φ := Finsupp.linearCombination ℂ (fun n => tr n ζ) with hΦ
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    ext n
    have h1 := h a
    rw [ha, norm_zero] at h1
    have h2 : (a.sum fun _ x => ‖x‖) ≤ 0 := by
      by_contra hh; push_neg at hh; nlinarith
    have := (norm_le_fsum a n).trans h2
    simpa using this
  set ψ := Finsupp.linearCombination ℂ (fun n => η n) with hψ
  have hψb : ∀ a, ‖ψ a‖ ≤ ‖η‖ * (a.sum fun _ x => ‖x‖) := by
    intro a
    rw [hψ, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (η.norm_coe_le_norm n) (norm_nonneg _)
  let e := LinearEquiv.ofInjective Φ inj
  let f : StrongDual ℂ (LinearMap.range Φ) :=
    (ψ.comp e.symm.toLinearMap).mkContinuous (‖η‖ / c) (by
      intro y
      obtain ⟨a, rfl⟩ := e.surjective y
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply]
      have h3 : ‖(e a : BoundedSequences)‖ = ‖e a‖ := rfl
      rw [← h3, LinearEquiv.ofInjective_apply]
      refine (hψb a).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [h a]) (norm_nonneg _))
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range Φ) f
  refine ⟨opOf g, opOf_mem g, ?_⟩
  ext n
  rw [opOf_apply]
  have h4 : tr n ζ = ((e (Finsupp.single n 1) : LinearMap.range Φ) : BoundedSequences) := by
    rw [LinearEquiv.ofInjective_apply, hΦ, Finsupp.linearCombination_single, one_smul]
  rw [h4, hg]
  simp [f, LinearMap.mkContinuous_apply, hψ]

lemma lc_tr_norm_le (δ : BoundedSequences) (a : ℤ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun n => tr n δ) a‖ ≤ ‖δ‖ * (a.sum fun _ x => ‖x‖) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_tr_le _ _) (norm_nonneg _)

lemma BB_perturb {ζ ζ' : BoundedSequences} {c d : ℝ} (h : BB ζ c) (hd : ‖ζ' - ζ‖ ≤ d) :
    BB ζ' (c - d) := by
  intro a
  have e : Finsupp.linearCombination ℂ (fun n => tr n ζ') a =
      Finsupp.linearCombination ℂ (fun n => tr n ζ) a +
        Finsupp.linearCombination ℂ (fun n => tr n (ζ' - ζ)) a := by
    simp only [Finsupp.linearCombination_apply]
    rw [← Finsupp.sum_add]
    congr 1; ext n x : 2
    simp [map_sub, smul_sub]
  rw [e]
  have h1 := h a
  have h2 := lc_tr_norm_le (ζ' - ζ) a
  have h3 := norm_sub_norm_le (Finsupp.linearCombination ℂ (fun n => tr n ζ) a)
    (-(Finsupp.linearCombination ℂ (fun n => tr n (ζ' - ζ)) a))
  rw [sub_neg_eq_add, norm_neg] at h3
  have h4 : 0 ≤ a.sum fun _ x => ‖x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

lemma sign_choice (S : Finset ℤ) (a : ℤ → ℂ) : ∃ s : ℂ → Bool,
    (∑ n ∈ S, ‖a n‖) / 2 ≤ ‖∑ n ∈ S, a n * (if s (a n) then 1 else -1)‖ := by
  have hre : ‖∑ n ∈ S, a n * (if decide (0 ≤ (a n).re) then 1 else -1)‖ ≥ ∑ n ∈ S, |(a n).re| := by
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.re_sum]
    have hnn : ∀ n, 0 ≤ (a n * (if decide (0 ≤ (a n).re) then 1 else -1)).re := by
      intro n
      by_cases h : 0 ≤ (a n).re <;> simp [h] <;> linarith [not_le.1 h]
    rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => hnn n)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : 0 ≤ (a n).re
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.1 h)]
  have him : ‖∑ n ∈ S, a n * (if decide (0 ≤ (a n).im) then 1 else -1)‖ ≥ ∑ n ∈ S, |(a n).im| := by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    rw [Complex.im_sum]
    have hnn : ∀ n, 0 ≤ (a n * (if decide (0 ≤ (a n).im) then 1 else -1)).im := by
      intro n
      by_cases h : 0 ≤ (a n).im <;> simp [h] <;> linarith [not_le.1 h]
    rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => hnn n)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : 0 ≤ (a n).im
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.1 h)]
  have htot : ∑ n ∈ S, ‖a n‖ ≤ ∑ n ∈ S, |(a n).re| + ∑ n ∈ S, |(a n).im| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => Complex.norm_le_abs_re_add_abs_im _
  by_cases hc : ∑ n ∈ S, |(a n).im| ≤ ∑ n ∈ S, |(a n).re|
  · exact ⟨fun z => decide (0 ≤ z.re), by linarith⟩
  · exact ⟨fun z => decide (0 ≤ z.im), by linarith⟩

/-- the pattern-sequences -/
def val (j : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ (Nat.unpair (Nat.log 4 k.toNat)).1 = j then
    match Encodable.decode (α := List Bool) (Nat.unpair (Nat.unpair (Nat.log 4 k.toNat)).2).2 with
    | some l => if k.toNat - 4 ^ Nat.log 4 k.toNat < l.length then
                  (if l.getD (k.toNat - 4 ^ Nat.log 4 k.toNat) false then 1 else -1) else 0
    | none => 0
  else 0

lemma norm_val_le (j : ℕ) (k : ℤ) : ‖val j k‖ ≤ 1 := by
  unfold val
  split_ifs
  · split
    · split_ifs <;> simp
    · simp
  · simp

lemma val_window (i j : ℕ) (l : List Bool) (o : ℕ) (ho : o < l.length) :
    val i ((4 ^ Nat.pair j (Nat.pair l.length (Encodable.encode l)) + o : ℕ) : ℤ) =
      if i = j then (if l.getD o false then 1 else -1) else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.pair j (Nat.pair l.length (Encodable.encode l)) := ⟨_, rfl⟩
  rw [← hc]
  have hlc : l.length ≤ c :=
    hc ▸ (Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)
  have hcp : c < 4 ^ c := Nat.lt_pow_self (by norm_num)
  have hlog : Nat.log 4 (4 ^ c + o) = c := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
    constructor
    · omega
    · rw [pow_succ]; omega
  unfold val
  simp only [Int.toNat_natCast, Nat.cast_nonneg, true_and]
  simp only [hlog, Nat.add_sub_cancel_left]
  simp only [hc, Nat.unpair_pair, Encodable.encodek]
  by_cases hij : j = i
  · subst hij; simp [ho]
  · simp [Ne.symm hij]
    intro h; exact absurd h hij

/-- the generic sequences -/
noncomputable def xi (j : ℕ) : BoundedSequences :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (val j) 1 (norm_val_le j)

lemma xi_apply (j : ℕ) (k : ℤ) : xi j k = val j k := rfl

lemma BB_of_window (ζ : BoundedSequences) (j : ℕ) (g : ℂ)
    (H : ∀ (l : List Bool) (o : ℕ), o < l.length →
      ζ ((4 ^ Nat.pair j (Nat.pair l.length (Encodable.encode l)) + o : ℕ) : ℤ) =
        g * (if l.getD o false then 1 else -1)) :
    BB ζ (‖g‖ / 2) := by
  intro a
  set N : ℕ := a.support.sup (fun n => n.natAbs) with hNdef
  have hN : ∀ n ∈ a.support, n.natAbs ≤ N := fun n hn => Finset.le_sup (f := fun n => n.natAbs) hn
  obtain ⟨s, hs⟩ := sign_choice a.support a
  set l : List Bool := List.ofFn (fun o : Fin (2 * N + 1) => s (a ((o : ℤ) - N))) with hl
  set c := Nat.pair j (Nat.pair l.length (Encodable.encode l)) with hc
  set m : ℤ := ((4 ^ c : ℕ) : ℤ) + N with hm
  have hev : (Finsupp.linearCombination ℂ (fun n => tr n ζ) a) m =
      ∑ n ∈ a.support, a n * ζ (m + n) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp
  have hterm : ∀ n ∈ a.support, a n * ζ (m + n) = g * (a n * (if s (a n) then 1 else -1)) := by
    intro n hn
    have h1 := hN n hn
    have ho : (n + N).toNat < l.length := by
      rw [hl, List.length_ofFn]; omega
    have h2 := H l (n + N).toNat ho
    have h3 : m + n = (((4 ^ c + (n + N).toNat : ℕ)) : ℤ) := by
      rw [hm]; push_cast; omega
    rw [h3, h2]
    have h4 : l.getD (n + N).toNat false = s (a n) := by
      rw [hl, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have ho' : (n + N).toNat < 2 * N + 1 := by omega
      simp only [ho', Option.getD_some, dif_pos]
      congr 2
      omega
    rw [h4]; ring
  have hsum : (Finsupp.linearCombination ℂ (fun n => tr n ζ) a) m =
      g * ∑ n ∈ a.support, a n * (if s (a n) then 1 else -1) := by
    rw [hev, Finset.mul_sum]; exact Finset.sum_congr rfl hterm
  have hle := BoundedContinuousFunction.norm_coe_le_norm
    (Finsupp.linearCombination ℂ (fun n => tr n ζ) a) m
  rw [hsum, norm_mul] at hle
  have : ‖g‖ / 2 * (a.sum fun _ x => ‖x‖) = ‖g‖ * ((∑ n ∈ a.support, ‖a n‖) / 2) := by
    rw [Finsupp.sum]; ring
  rw [this]
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg g)).trans hle

lemma top_of_BB {W : Submodule ℂ BoundedSequences}
    (hW : ∀ b ∈ shiftCommutant, ∀ x ∈ W, b x ∈ W) {ζ : BoundedSequences} (hζ : ζ ∈ W)
    {c : ℝ} (hc : 0 < c) (h : BB ζ c) : W = ⊤ :=
  eq_top_iff.2 fun η _ => by
    obtain ⟨T, hT, rfl⟩ := generic_of_BB hc h η
    exact hW T hT ζ hζ

lemma BB_comb (s : Finset ℕ) (g : ℕ → ℂ) (j : ℕ) (hj : j ∈ s) :
    BB (∑ i ∈ s, g i • xi i) (‖g j‖ / 2) := by
  apply BB_of_window _ j
  intro l o ho
  have : ∀ i ∈ s, g i * val i ((4 ^ Nat.pair j (Nat.pair l.length (Encodable.encode l)) + o : ℕ) : ℤ)
      = if i = j then g j * (if l.getD o false then 1 else -1) else 0 := by
    intro i _
    rw [val_window i j l o ho]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
    Finset.sum_apply, xi_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' s j, if_pos hj]

lemma BB_xi0 : BB (xi 0) (1 / 2) := by
  have := BB_comb {0} (fun _ => 1) 0 (Finset.mem_singleton_self 0)
  simpa using this

lemma quot_bound (M : Submodule ℂ BoundedSequences) [IsClosed (M : Set BoundedSequences)]
    (b : BoundedSequences →L[ℂ] BoundedSequences) (hb : ∀ x ∈ M, b x ∈ M)
    (y : BoundedSequences ⧸ M) : ‖M.mapQ M b.toLinearMap hb y‖ ≤ ‖b‖ * ‖y‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hε' : 0 < ε / (‖b‖ + 1) := by positivity
  obtain ⟨x, hx, hxn⟩ := QuotientAddGroup.exists_norm_mk_lt (S := M.toAddSubgroup) y hε'
  have hx' : M.mkQ x = y := by rw [← hx]; rfl
  have hxn' : ‖x‖ < ‖y‖ + ε / (‖b‖ + 1) := hxn
  subst hx'
  have key : ‖(M.mapQ M (b : BoundedSequences →ₗ[ℂ] BoundedSequences) hb) (M.mkQ x)‖ ≤ ‖b x‖ := by
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply]; exact Submodule.Quotient.norm_mk_le (S := M) (b x)
  have h2 := b.le_opNorm x
  have h3 : ‖b‖ * ‖x‖ ≤ ‖b‖ * (‖M.mkQ x‖ + ε / (‖b‖ + 1)) :=
    mul_le_mul_of_nonneg_left hxn'.le (norm_nonneg _)
  have h4 : ‖b‖ * (ε / (‖b‖ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg b]
  rw [mul_add] at h3
  linarith

def Inv (W : Submodule ℂ BoundedSequences) : Prop :=
  ∀ b ∈ shiftCommutant, ∀ x ∈ W, b x ∈ W

lemma exists_max : ∃ M : Submodule ℂ BoundedSequences, Inv M ∧ xi 0 ∉ M ∧
    ∀ W, Inv W → xi 0 ∉ W → M ≤ W → W ≤ M := by
  have hne : xi 0 ≠ 0 := by
    intro h0
    have := BB_xi0 (Finsupp.single 0 1)
    rw [Finsupp.linearCombination_single, one_smul, h0, map_zero, norm_zero,
      Finsupp.sum_single_index (by simp)] at this
    norm_num at this
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {W : Submodule ℂ BoundedSequences | Inv W ∧ xi 0 ∉ W}
    (by
      intro c hc hch y hy
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
      · intro b hb x hx
        obtain ⟨w, hw, hxw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).1 hx
        exact (le_sSup hw : w ≤ sSup c) ((hc hw).1 b hb x hxw)
      · intro hx
        obtain ⟨w, hw, hxw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).1 hx
        exact (hc hw).2 hxw)
    ⊥ ⟨fun b _ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero], by
      rw [Submodule.mem_bot]; exact hne⟩
  exact ⟨M, hM.prop.1, hM.prop.2, fun W h1 h2 h3 => hM.le_of_ge ⟨h1, h2⟩ h3⟩

lemma max_closed (M : Submodule ℂ BoundedSequences) (h1 : Inv M) (h2 : xi 0 ∉ M)
    (h3 : ∀ W, Inv W → xi 0 ∉ W → M ≤ W → W ≤ M) : IsClosed (M : Set BoundedSequences) := by
  have hinv : Inv M.topologicalClosure := by
    intro b hb
    have := Submodule.topologicalClosure_mem_invtSubmodule (f := b)
      (s := M) (by
        rw [Module.End.mem_invtSubmodule]
        intro x hx; exact h1 b hb x hx)
    rw [Module.End.mem_invtSubmodule] at this
    intro x hx; exact this hx
  have hn : xi 0 ∉ M.topologicalClosure := by
    intro hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
    obtain ⟨ζ, hζ, hd⟩ := hx (1 / 4) (by norm_num)
    have hBB := BB_perturb BB_xi0 (ζ' := ζ) (d := 1 / 4) (by
      rw [dist_eq_norm] at hd; rw [← norm_neg, neg_sub]; exact hd.le)
    have := top_of_BB h1 hζ (by norm_num) hBB
    exact h2 (this ▸ Submodule.mem_top)
  have := h3 _ hinv hn M.le_topologicalClosure
  have heq : M.topologicalClosure = M := le_antisymm this M.le_topologicalClosure
  rw [← heq]; exact M.isClosed_topologicalClosure

theorem hasIrr : hasIrreducibleRepresentation false := by
  obtain ⟨M, h1, h2, h3⟩ := exists_max
  haveI : IsClosed (M : Set BoundedSequences) := max_closed M h1 h2 h3
  let πf : shiftCommutant → ((BoundedSequences ⧸ M) →L[ℂ] (BoundedSequences ⧸ M)) := fun b =>
    LinearMap.mkContinuous (M.mapQ M ((b : BoundedSequences →L[ℂ] BoundedSequences) :
        BoundedSequences →ₗ[ℂ] BoundedSequences) (fun x hx => h1 b b.2 x hx)) ‖b‖
      (quot_bound M _ _)
  have πapp : ∀ b x, πf b (M.mkQ x) = M.mkQ ((b : BoundedSequences →L[ℂ] BoundedSequences) x) := by
    intro b x; rfl
  let π : shiftCommutant →ₐ[ℂ] ((BoundedSequences ⧸ M) →L[ℂ] (BoundedSequences ⧸ M)) :=
    { toFun := πf
      map_one' := by
        ext y; obtain ⟨x, rfl⟩ := M.mkQ_surjective y; rw [πapp]; rfl
      map_mul' := by
        intro a b; ext y; obtain ⟨x, rfl⟩ := M.mkQ_surjective y
        rw [ContinuousLinearMap.mul_apply, πapp, πapp, πapp]; rfl
      map_zero' := by
        ext y; obtain ⟨x, rfl⟩ := M.mkQ_surjective y; rw [πapp]; simp
      map_add' := by
        intro a b; ext y; obtain ⟨x, rfl⟩ := M.mkQ_surjective y
        rw [ContinuousLinearMap.add_apply, πapp, πapp, πapp, ← map_add]; rfl
      commutes' := by
        intro r; ext y; obtain ⟨x, rfl⟩ := M.mkQ_surjective y
        rw [πapp]
        simp [Algebra.algebraMap_eq_smul_one] }
  have πapp' : ∀ b x, π b (M.mkQ x) = M.mkQ ((b : BoundedSequences →L[ℂ] BoundedSequences) x) :=
    πapp
  refine ⟨BoundedSequences ⧸ M, inferInstance, inferInstance, inferInstance, ?_, π, ?_, ?_⟩
  · intro hfin
    obtain ⟨s, g, hsum, j, hj, hgj⟩ := not_linearIndependent_iff.1
      (Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (fun i : ℕ => M.mkQ (xi i)))
    have hz : (∑ i ∈ s, g i • xi i) ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa using hsum
    have hBB := BB_comb s g j hj
    have := top_of_BB h1 hz (by positivity) hBB
    exact h2 (this ▸ Submodule.mem_top)
  · refine AddMonoidHomClass.continuous_of_bound π 1 fun b => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    exact quot_bound M _ (fun x hx => h1 b b.2 x hx) y
  · intro V _ hV
    let W := V.comap M.mkQ
    have hWinv : Inv W := by
      intro b hb x hx
      have := hV ⟨b, hb⟩ (M.mkQ x) hx
      rw [πapp'] at this
      exact this
    have hMW : M ≤ W := by
      intro x hx
      show M.mkQ x ∈ V
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hx]
      exact V.zero_mem
    by_cases hx0 : xi 0 ∈ W
    · right
      have := top_of_BB hWinv hx0 (by norm_num) BB_xi0
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := M.mkQ_surjective y
      have hx : x ∈ W := this ▸ Submodule.mem_top
      exact hx
    · left
      have hWM := h3 W hWinv hx0 hMW
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := M.mkQ_surjective y
      have hx : x ∈ W := hy
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hWM hx

end OMA.S_mo_275144.Aux

theorem OMA.solution : type_of% @OMA.S_mo_275144.main := by
  refine ⟨OMA.S_mo_275144.Aux.hasIrr, ?_⟩
  obtain ⟨X, i1, i2, i3, hfin, π, hc, hirr⟩ := OMA.S_mo_275144.Aux.hasIrr
  exact ⟨X, i1, i2, i3, hfin, π, hc, fun V _ hV => hirr V (fun h => absurd h (by decide)) hV⟩
