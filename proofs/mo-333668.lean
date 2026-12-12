import OMAStatements.S_mo_333668
import Mathlib

-- Problem: mo-333668
-- Upstream: https://mathoverflow.net/questions/333668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_333668

open OMA.S_mo_333668

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
  {u : G → ZMod p} {v : G → A} {t : G}

lemma char_one {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f) :
    f 1 = 0 := by
  have h := hf.2 1 1
  simp only [one_mul] at h
  exact add_left_cancel (show f 1 + f 1 = f 1 + 0 by rw [add_zero, ← h])

lemma char_inv {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (g : G) : f g⁻¹ = -f g := by
  have h := hf.2 g⁻¹ g
  rw [inv_mul_cancel, char_one hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma char_pow {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (g : G) (n : ℕ) : f (g ^ n) = n • f g := by
  induction n with
  | zero => simp [char_one hf]
  | succ n ih => rw [pow_succ, hf.2, ih, succ_nsmul]

lemma u_pow (hu : CharMap u) (ht : u t = 1) (n : ℕ) :
    u (t ^ n) = (n : ZMod p) := by
  rw [char_pow hu, ht, nsmul_eq_mul, mul_one]

lemma char_conj {D : Type*} [AddCommGroup D] {f : G → D} (hf : CharMap f)
    (a h : G) : f (a * h * a⁻¹) = f h := by
  rw [hf.2, hf.2, char_inv hf]
  abel

lemma p_smul_zero (a : A) : p • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

omit [TopologicalSpace G] in
lemma corr_succ (n : ℕ) :
    correction v t (n + 1) = correction v t n - v (t ^ n) := by
  simp [correction, Finset.sum_range_succ, sub_eq_add_neg, add_comm]

lemma corr_add (hv : CharMap v) (n m : ℕ) :
    correction v t (n + m) = correction v t n + correction v t m - n • v (t ^ m) := by
  induction m with
  | zero => simp [correction, char_one hv]
  | succ m ih =>
    rw [← Nat.add_assoc, corr_succ, corr_succ, ih, pow_add t n m,
      hv.2 (t ^ n) (t ^ m), pow_succ t m, hv.2 (t ^ m) t, smul_add, char_pow hv t n]
    abel

lemma primitive_test (hu : CharMap u) (ht : u t = 1)
    {b : G → A} (hb : Primitive u v b) :
    Test u v t (fun g => if u g = 0 then b g else 0) := by
  have hmul (x y : G) : b (x * y) = b x + b y - u x • v y := by
    rw [← hb.2 x y]
    abel
  have hb1 : b 1 = 0 := by
    simpa [char_one hu] using hb.2 1 1
  have hpow (n : ℕ) : b (t ^ n) = n • b t + correction v t n := by
    induction n with
    | zero => simp [hb1, correction]
    | succ n ih =>
      rw [pow_succ', hmul, ht, one_smul, ih, corr_succ, succ_nsmul]
      abel
  refine ⟨hu.1.comp₂ hb.1 (fun a c => if a = 0 then c else 0), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x y hx hy
    simp [hx, hy, hu.2, hmul]
  · intro h hh
    have hc : u (t * h * t⁻¹) = 0 := (char_conj hu t h).trans hh
    have he := hmul (t * h * t⁻¹) t
    rw [hc, zero_smul, sub_zero, show (t * h * t⁻¹) * t = t * h by group,
      hmul t h, ht, one_smul] at he
    simp only [hc, hh, if_true]
    grind
  · simp [u_pow hu ht, hpow, p_smul_zero]

omit [Module (ZMod p) A] in
lemma conjugate_test (hu : CharMap u) (hv : CharMap v) {L : G → A}
    (hL : Test u v t L) (h : G) (hh : u h = 0) (n : ℕ) :
    L (t ^ n * h * (t ^ n)⁻¹) = L h - n • v h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : t ^ (n + 1) * h * (t ^ (n + 1))⁻¹ =
        t * (t ^ n * h * (t ^ n)⁻¹) * t⁻¹ := by
      rw [pow_succ']
      group
    rw [he, hL.2.2.2.1 _ ((char_conj hu _ _).trans hh), ih, char_conj hv,
      succ_nsmul]
    abel

lemma formula_repr (hu : CharMap u) (hv : CharMap v) (ht : u t = 1)
    {L : G → A} (hL : Test u v t L) (h : G) (hh : u h = 0)
    (n : ℕ) (hn : n < p + p) :
    formula u v t L (h * t ^ n) = L h + correction v t n := by
  have hu' : u (h * t ^ n) = (n : ZMod p) := by rw [hu.2, hh, zero_add, u_pow hu ht]
  by_cases hn' : n < p
  · simp [formula, hu', ZMod.val_natCast_of_lt hn']
  · let m := n - p
    have hm : m < p := by dsimp [m]; omega
    have he : n = p + m := by dsimp [m]; omega
    have hval : (u (h * t ^ n)).val = m := by
      rw [hu', he, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.val_natCast_of_lt hm]
    have htp : u (t ^ p) = 0 := by rw [u_pow hu ht, ZMod.natCast_self]
    have harg : h * t ^ n * (t ^ m)⁻¹ = h * t ^ p := by
      rw [he, pow_add]
      group
    unfold formula
    rw [hval, harg, hL.2.2.1 _ _ hh htp, hL.2.2.2.2, he, corr_add hv,
      p_smul_zero, sub_zero, add_assoc]

lemma formula_primitive [IsTopologicalGroup G] (hu : CharMap u) (hv : CharMap v)
    (ht : u t = 1) {L : G → A} (hL : Test u v t L) :
    Primitive u v (formula u v t L) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hu.1.eventually_eq x,
      (hL.1.comp_continuous (continuous_mul_const ((t ^ (u x).val)⁻¹))).eventually_eq x]
      with y hy hyl
    simpa only [formula, hy, Function.comp_apply] using congrArg (· + correction v t (u x).val) hyl
  · intro x y
    let n := (u x).val
    let m := (u y).val
    let h := x * (t ^ n)⁻¹
    let k := y * (t ^ m)⁻¹
    have hn : n < p := ZMod.val_lt _
    have hm : m < p := ZMod.val_lt _
    have hn' : (n : ZMod p) = u x := ZMod.natCast_zmod_val _
    have hh : u h = 0 := by
      simp only [h, hu.2, char_inv hu, u_pow hu ht, hn', add_neg_cancel]
    have hm' : (m : ZMod p) = u y := ZMod.natCast_zmod_val _
    have hk : u k = 0 := by
      simp only [k, hu.2, char_inv hu, u_pow hu ht, hm', add_neg_cancel]
    have hx : h * t ^ n = x := by dsimp [h]; group
    have hy : k * t ^ m = y := by dsimp [k]; group
    have hxy : h * (t ^ n * k * (t ^ n)⁻¹) * t ^ (n + m) = x * y := by
      rw [← hx, ← hy, pow_add]
      group
    have hker : u (h * (t ^ n * k * (t ^ n)⁻¹)) = 0 := by
      rw [hu.2, hh, char_conj hu, hk, add_zero]
    have hfx : formula u v t L x = L h + correction v t n :=
      hx ▸ formula_repr hu hv ht hL h hh n (by omega)
    have hfy : formula u v t L y = L k + correction v t m :=
      hy ▸ formula_repr hu hv ht hL k hk m (by omega)
    have hfxy : formula u v t L (x * y) =
        L (h * (t ^ n * k * (t ^ n)⁻¹)) + correction v t (n + m) :=
      hxy ▸ formula_repr hu hv ht hL _ hker _ (by omega)
    have hvy : v y = v k + v (t ^ m) := hy ▸ hv.2 k (t ^ m)
    rw [hfx, hfy, hfxy, hL.2.2.1 _ _ hh ((char_conj hu _ _).trans hk),
      conjugate_test hu hv hL k hk n, corr_add hv, hvy, ← hn', Nat.cast_smul_eq_nsmul,
      smul_add]
    abel

lemma shift_sum {D : Type*} [AddCommMonoid D] (a : ZMod p) (f : ZMod p → D) :
    (∑ i : ZMod p, f (i - a)) = ∑ i : ZMod p, f i :=
  (Equiv.subRight a).sum_comp f

variable {B : Type*} [AddCommGroup B] [DistribMulAction G B]

lemma norm_primitive (hu : CharMap u) (ht : u t = 1)
    (j : A →+ B) (readRoot : B → A)
    (hread : ∀ x, p • x = (0 : B) → j (readRoot x) = x)
    (hj : Function.Injective j) (hfixed : ∀ (g : G) x, g • j x = j x)
    (hloc : ∀ x : B, IsLocallyConstant (fun g : G => g • x))
    (r : B) (hr : ∀ g : G, j (v g) = g • r - r)
    (z s : B) (hz : NormFiber u t (p • r) z) (hs : p • s = z) :
    (∀ g i, j (readRoot (ratio u t s g i)) = ratio u t s g i) ∧
    (∀ g, ∑ i : ZMod p, readRoot (ratio u t s g i) = v g) ∧
    Primitive u v (moment u t readRoot s) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let F : ZMod p → B := fun i => (t ^ i.val) • s
  change (∀ h, u h = 0 → h • z = z) ∧ _ at hz
  have hroot (g : G) (i : ZMod p) :
      j (readRoot (ratio u t s g i)) = ratio u t s g i := by
    apply hread
    unfold ratio
    rw [nsmul_sub, smul_comm p g, smul_comm p (t ^ (i - u g).val),
      smul_comm p (t ^ i.val), hs, ← mul_smul]
    let k := (t ^ i.val)⁻¹ * (g * t ^ (i - u g).val)
    have hk : u k = 0 := by
      dsimp [k]
      rw [hu.2, hu.2, char_inv hu, u_pow hu ht, u_pow hu ht,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      abel
    have he : t ^ i.val * k = g * t ^ (i - u g).val := by
      dsimp [k]
      group
    rw [← he, mul_smul, hz.1 _ hk, sub_self]
  have hnorm : p • (∑ i : ZMod p, F i) = p • r := by
    rw [Finset.smul_sum]
    change (∑ i : ZMod p, p • ((t ^ i.val) • s)) = p • r
    simp only [smul_comm p (t ^ (_ : ZMod p).val), hs]
    exact hz.2
  have hker : p • ((∑ i : ZMod p, F i) - r) = 0 := by
    rw [nsmul_sub, hnorm, sub_self]
  have hdiff (g : G) :
      g • (∑ i : ZMod p, F i) - (∑ i : ZMod p, F i) = g • r - r := by
    have h := hfixed g (readRoot ((∑ i : ZMod p, F i) - r))
    rw [hread _ hker, smul_sub] at h
    calc
      _ = (g • (∑ i : ZMod p, F i) - g • r) - ((∑ i : ZMod p, F i) - r)
          + (g • r - r) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  let q : G → ZMod p → A := fun g i => readRoot (ratio u t s g i)
  have hsum (g : G) : (∑ i : ZMod p, q g i) = v g := by
    apply hj
    rw [map_sum, hr]
    change (∑ i : ZMod p, j (readRoot (ratio u t s g i))) = _
    simp only [hroot]
    change (∑ i : ZMod p, (g • F (i - u g) - F i)) = _
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, shift_sum, hdiff]
  have hcomp (x y : G) (i : ZMod p) : q (x * y) i = q x i + q y (i - u x) := by
    have hi : i - u (x * y) = (i - u x) - u y := by rw [hu.2, sub_sub]
    apply hj
    change j (readRoot (ratio u t s (x * y) i)) =
      j (readRoot (ratio u t s x i) + readRoot (ratio u t s y (i - u x)))
    rw [map_add, hroot, hroot, ← hfixed x (readRoot (ratio u t s y (i - u x))), hroot]
    change (x * y) • F (i - u (x * y)) - F i =
      (x • F (i - u x) - F i) + x • (y • F ((i - u x) - u y) - F (i - u x))
    rw [hi, mul_smul, smul_sub]
    abel
  refine ⟨hroot, hsum, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hnear : ∀ᶠ g in nhds x, ∀ i : ZMod p, g • F (i - u x) = x • F (i - u x) :=
      (Filter.eventually_all_finite (Set.toFinite (Set.univ : Set (ZMod p)))).2
        (fun i _ => (hloc (F (i - u x))).eventually_eq x) |>.mono (fun _ h i => h i (Set.mem_univ _))
    filter_upwards [hu.1.eventually_eq x, hnear] with g hg hgf
    unfold moment
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change i • readRoot (g • F (i - u g) - F i) = i • readRoot (x • F (i - u x) - F i)
    rw [hg, hgf]
  · intro x y
    change -(∑ i : ZMod p, i • q y i) - (-(∑ i : ZMod p, i • q (x * y) i)) +
      (-(∑ i : ZMod p, i • q x i)) = u x • v y
    have hweight : (∑ i : ZMod p, i • q y (i - u x)) =
        ∑ i : ZMod p, (i + u x) • q y i := by
      simpa only [sub_add_cancel] using shift_sum (u x) (fun i => (i + u x) • q y i)
    simp only [hcomp, smul_add, Finset.sum_add_distrib]
    rw [hweight]
    simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum]
    abel

end OMA.Aux_mo_333668

open OMA.S_mo_333668 OMA.Aux_mo_333668 in
theorem OMA.solution : type_of% @OMA.S_mo_333668.main := by
  intro G A _ _ _ p hp _ _ u v hu hv
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, fun x y => by simp [h x]⟩
  · intro h
    exact ⟨IsLocallyConstant.const 0, fun x y => by simp [h y]⟩
  · intro h
    push Not at h
    obtain ⟨g, hg⟩ := h
    refine ⟨g ^ ((u g)⁻¹).val, ?_⟩
    rw [char_pow hu, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hg]
  · intro t ht
    refine ⟨?_, fun L hL => formula_primitive hu hv ht hL, ?_⟩
    · constructor
      · rintro ⟨b, hb⟩
        exact ⟨_, primitive_test hu ht hb⟩
      · rintro ⟨L, hL⟩
        exact ⟨_, formula_primitive hu hv ht hL⟩
    · intro B _ _ j readRoot hread hj hfixed hloc hdiv eval heval r hr hzero
      have ha (g : G) : g • (p • r) = p • r := by
        have h := congrArg (fun x : B => p • x) (hr g)
        rw [← j.map_nsmul p (v g), p_smul_zero, map_zero, nsmul_sub, smul_comm p g] at h
        exact sub_eq_zero.mp h.symm
      obtain ⟨z, hz⟩ := (heval _ ha).mp hzero
      obtain ⟨s, hs⟩ := hdiv z
      refine ⟨⟨z, s, hz, hs⟩, ?_⟩
      intro z s hz hs
      obtain ⟨hroot, hsum, hb⟩ :=
        norm_primitive hu ht j readRoot hread hj hfixed hloc r hr z s hz hs
      exact ⟨hroot, hsum, hb, primitive_test hu ht hb⟩
