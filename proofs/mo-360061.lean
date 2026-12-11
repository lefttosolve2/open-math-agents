-- Upstream: statements/mo-360061.lean (declaration OMA.S_mo_360061.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_360061
import Mathlib

open OMA.S_mo_360061 Polynomial

namespace SB360061

lemma natSum_eq (m : Nat) (δ : Fin m → Nat) : natSum m δ = ∑ i, δ i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [natSum, ih]
    rfl

lemma part1 : Part1 := by
  intro g m δ h ⟨i₀, hi₀⟩
  rw [natSum_eq] at h
  have hle : δ i₀ ≤ ∑ i, δ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hs := Finset.add_sum_erase Finset.univ δ (Finset.mem_univ i₀)
  refine ⟨by omega, i₀, by omega, fun i hi => ?_⟩
  have h0 : ∑ j ∈ Finset.univ.erase i₀, δ j = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

lemma part2 : Part2 := by
  intro C hpa
  have key : ∀ d : Nat, 1 ≤ d → C.h0 (d : Int) = d ∧ C.h1 (d : Int) = 0 := by
    intro d hd
    have a := C.riemann_roch d
    have b := C.h1_vanish d (by rw [hpa]; push_cast; omega)
    rw [hpa] at a
    refine ⟨?_, b⟩
    rw [b] at a
    push_cast at a
    omega
  have k3 := key 3 (by norm_num)
  have k1 := key 1 (by norm_num)
  push_cast at k3 k1
  refine ⟨key, k3, ?_, ?_⟩
  · intro h0 h1 im ha hb
    rw [k3.1, k3.2] at ha
    rw [k3.1] at hb
    push_cast at ha
    constructor <;> constructor <;> intro <;> omega
  · intro dZ hd
    subst hd
    norm_num
    exact ⟨k1.2, k1.1⟩

variable {k : Type} [Field k]

lemma finSum_eq (n : Nat) (a : Nat → k) : finSum n a = ∑ i ∈ Finset.range (n + 1), a i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Finset.sum_range_succ _ (n + 1)]

def Rep (p : k[X]) (f : OMA.S_mo_360061.Poly k) : Prop := ∀ n, p.coeff n = f n

lemma rep_mul {p q : k[X]} {f g : OMA.S_mo_360061.Poly k} (hp : Rep p f) (hq : Rep q g) :
    Rep (p * q) (polyMul f g) := by
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  show _ = finSum n (fun i => f i * g (n - i))
  rw [finSum_eq]
  exact Finset.sum_congr rfl (fun i _ => by rw [hp, hq])

lemma rep_add {p q : k[X]} {f g : OMA.S_mo_360061.Poly k} (hp : Rep p f) (hq : Rep q g) :
    Rep (p + q) (polyAdd f g) := by
  intro n; rw [coeff_add, hp, hq]; rfl

lemma rep_C (c : k) : Rep (C c) (polyConst c) := by
  intro n; rw [coeff_C]; rfl

lemma rep_smul (c : k) {p : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) : Rep (C c * p) (polySmul c f) := by
  intro n; rw [coeff_C_mul, hp]; rfl

lemma rep_pow {p : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) (n : Nat) : Rep (p ^ n) (polyPow f n) := by
  induction n with
  | zero => rw [pow_zero, ← C_1]; exact rep_C 1
  | succ n ih => rw [pow_succ]; exact rep_mul ih hp

lemma rep_compsum {pu : k[X]} {u : OMA.S_mo_360061.Poly k} (hu : Rep pu u) (P : OMA.S_mo_360061.Poly k) (d : Nat) :
    Rep (∑ i ∈ Finset.range (d + 1), C (P i) * pu ^ i) (polyComp d P u) := by
  induction d with
  | zero => show Rep _ (polyConst (P 0)); simpa using rep_C (P 0)
  | succ d ih =>
    rw [Finset.sum_range_succ]
    exact rep_add ih (rep_smul _ (rep_pow hu _))

lemma rep_comp {pu pP : k[X]} {u P : OMA.S_mo_360061.Poly k} (hu : Rep pu u) (hP : Rep pP P) (d : Nat)
    (hd : pP.natDegree ≤ d) : Rep (pP.comp pu) (polyComp d P u) := by
  have e : pP.comp pu = ∑ i ∈ Finset.range (d + 1), C (P i) * pu ^ i := by
    rw [comp_eq_sum_left, sum_over_range' _ (fun n => by simp) (d + 1) (by omega)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hP])
  rw [e]; exact rep_compsum hu P d

lemma rep_eval {p : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) (d : Nat) (hd : p.natDegree ≤ d) (t : k) :
    polyEval d f t = p.eval t := by
  rw [eval_eq_sum_range' (n := d + 1) (by omega)]
  show finSum d (fun i => f i * t ^ i) = _
  rw [finSum_eq]
  exact Finset.sum_congr rfl (fun i _ => by rw [hp])

lemma rep_deriv {p : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) : Rep (derivative p) (polyDeriv f) := by
  intro n
  rw [coeff_derivative, hp]
  show _ = ((n + 1 : Nat) : k) * f (n + 1)
  push_cast; ring

lemma rep_deg {p : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) (d : Nat) : DegLe d f ↔ p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h N hN => by rw [hp]; exact h N hN, fun h N hN => by rw [← hp]; exact h N hN⟩

lemma rep_exists (d : Nat) (f : OMA.S_mo_360061.Poly k) (hf : DegLe d f) : ∃ p : k[X], Rep p f ∧ p.natDegree ≤ d := by
  have hp : Rep (∑ i ∈ Finset.range (d + 1), C (f i) * X ^ i) f := by
    intro n
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      exact (hf n (by omega)).symm
  exact ⟨_, hp, (rep_deg hp d).mp hf⟩

lemma rep_inj {p q : k[X]} {f g : OMA.S_mo_360061.Poly k} (hp : Rep p f) (hq : Rep q g) (h : p = q) : f = g := by
  funext n; rw [← hp n, ← hq n, h]

lemma rep_uniq {p q : k[X]} {f : OMA.S_mo_360061.Poly k} (hp : Rep p f) (hq : Rep q f) : p = q := by
  ext n; rw [hp, hq]

lemma rep_coeff (p : k[X]) : Rep p (fun n => p.coeff n) := fun _ => rfl

lemma comp_zero {u P : k[X]} (hu : u.natDegree = 2) (h : P.comp u = 0) : P = 0 := by
  have h1 := natDegree_comp (p := P) (q := u)
  rw [h, hu, natDegree_zero] at h1
  have h2 : P.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h2] at h ⊢
  rw [C_comp] at h
  rw [h]

lemma uniq (u : k[X]) (hu : u.natDegree = 2) (P Q : k[X])
    (h : P.comp u + X * u * Q.comp u = 0) : P = 0 ∧ Q = 0 := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hu; omega
  by_cases hQ : Q = 0
  · rw [hQ, zero_comp, mul_zero, add_zero] at h
    exact ⟨comp_zero hu h, hQ⟩
  · exfalso
    have hQc : Q.comp u ≠ 0 := fun h0 => hQ (comp_zero hu h0)
    have e : P.comp u = -(X * u * Q.comp u) := eq_neg_of_add_eq_zero_left h
    have d1 := natDegree_comp (p := P) (q := u)
    have d2 := natDegree_comp (p := Q) (q := u)
    have d3 : (X * u * Q.comp u).natDegree = 1 + 2 + Q.natDegree * 2 := by
      rw [natDegree_mul (mul_ne_zero X_ne_zero hu0) hQc, natDegree_mul X_ne_zero hu0,
        natDegree_X, hu, d2, hu]
    rw [e, natDegree_neg, d3, hu] at d1
    omega

lemma decomp (u : k[X]) (hu : u.Monic) (hu2 : u.natDegree = 2) :
    ∀ (n : Nat) (p : k[X]), p.natDegree ≤ n →
      ∃ P Q : k[X], P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧ p = P.comp u + X * Q.comp u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    by_cases h1 : p.natDegree ≤ 1
    · refine ⟨C (p.coeff 0), C (p.coeff 1), by simp, by simp, ?_⟩
      rw [C_comp, C_comp]
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
      ring
    · have hu1 : u ≠ 1 := by intro h; rw [h, natDegree_one] at hu2; omega
      have hr := natDegree_modByMonic_lt p hu hu1
      have hq := natDegree_divByMonic p hu
      obtain ⟨P, Q, hP, hQ, e⟩ := ih (n - 2) (by omega) (p /ₘ u) (by omega)
      have hr1 : (p %ₘ u).natDegree ≤ 1 := by omega
      have hsplit := modByMonic_add_div p u
      refine ⟨X * P + C ((p %ₘ u).coeff 0), X * Q + C ((p %ₘ u).coeff 1), ?_, ?_, ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by simp))
        have := natDegree_X_le (R := k); omega
      · refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by simp))
        have := natDegree_X_le (R := k); omega
      · rw [add_comp, add_comp, mul_comp, mul_comp, X_comp, C_comp, C_comp]
        conv_lhs => rw [← hsplit, e, eq_X_add_C_of_natDegree_le_one hr1]
        ring

-- p = P(u) + X*u*Q1(u) + C c * X
lemma decomp2 (u : k[X]) (hu : u.Monic) (hu2 : u.natDegree = 2) (n : Nat) (p : k[X])
    (hp : p.natDegree ≤ n) :
    ∃ P Q : k[X], ∃ c : k, P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
      p = P.comp u + X * u * Q.comp u + C c * X := by
  obtain ⟨P, Q, hP, hQ, e⟩ := decomp u hu hu2 n p hp
  refine ⟨P, Q.divX, Q.coeff 0, hP, (natDegree_divX_le).trans hQ, ?_⟩
  conv_lhs => rw [e, ← divX_mul_X_add Q]
  rw [add_comp, mul_comp, X_comp, C_comp]
  ring

lemma decomp_unique (pu pv : k[X]) (u v : OMA.S_mo_360061.Poly k) (hu : Rep pu u) (hv : Rep pv v)
    (hu2 : pu.natDegree = 2) (hvx : pv = X * pu) (d : Nat) (f : OMA.S_mo_360061.Poly k)
    (pr pr' : OMA.S_mo_360061.Poly k × OMA.S_mo_360061.Poly k)
    (h1 : DegLe d pr.1 ∧ DegLe d pr.2 ∧ f = polyAdd (polyComp d pr.1 u) (polyMul v (polyComp d pr.2 u)))
    (h2 : DegLe d pr'.1 ∧ DegLe d pr'.2 ∧ f = polyAdd (polyComp d pr'.1 u) (polyMul v (polyComp d pr'.2 u))) :
    pr' = pr := by
  obtain ⟨A, hA, dA⟩ := rep_exists d _ h1.1
  obtain ⟨B, hB, dB⟩ := rep_exists d _ h1.2.1
  obtain ⟨A', hA', dA'⟩ := rep_exists d _ h2.1
  obtain ⟨B', hB', dB'⟩ := rep_exists d _ h2.2.1
  have r1 : Rep (A.comp pu + pv * B.comp pu) f := by
    rw [h1.2.2]; exact rep_add (rep_comp hu hA d dA) (rep_mul hv (rep_comp hu hB d dB))
  have r2 : Rep (A'.comp pu + pv * B'.comp pu) f := by
    rw [h2.2.2]; exact rep_add (rep_comp hu hA' d dA') (rep_mul hv (rep_comp hu hB' d dB'))
  have e := rep_uniq r1 r2
  have z := uniq pu hu2 (A - A') (B - B') (by
    rw [sub_comp, sub_comp, ← hvx]; linear_combination e)
  have ea : A = A' := sub_eq_zero.mp z.1
  have eb : B = B' := sub_eq_zero.mp z.2
  subst ea eb
  exact Prod.ext (rep_inj hA' hA rfl) (rep_inj hB' hB rfl)

lemma polyEval3 (f : OMA.S_mo_360061.Poly k) (t : k) :
    polyEval 3 f t = f 0 + f 1 * t + f 2 * t ^ 2 + f 3 * t ^ 3 := by
  simp [polyEval, finSum]

lemma rep_cuspX : Rep (X ^ 2 : k[X]) cuspX := by
  intro n; rw [coeff_X_pow]; rfl

lemma rep_cuspY : Rep (X ^ 3 : k[X]) cuspY := by
  intro n; rw [coeff_X_pow]; rfl

lemma rep_nodeU : Rep (X ^ 2 - X : k[X]) nodeU := by
  intro n
  rw [coeff_sub, coeff_X_pow, coeff_X]
  show _ = if n = 2 then 1 else if n = 1 then -1 else 0
  rcases n with _ | _ | _ | n <;> simp

lemma rep_nodeV : Rep (X ^ 3 - X ^ 2 : k[X]) nodeV := by
  intro n
  rw [coeff_sub, coeff_X_pow, coeff_X_pow]
  show _ = if n = 3 then 1 else if n = 2 then -1 else 0
  rcases n with _ | _ | _ | _ | n <;> simp

lemma monic_u : (X ^ 2 - X : k[X]).Monic := by
  exact monic_X_pow_sub (by rw [degree_X]; norm_num)

lemma deg_u : (X ^ 2 - X : k[X]).natDegree = 2 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp

lemma part3 : Part3 := by
  intro k _
  refine ⟨?_, fun t => by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf h1
    refine ⟨(f 0, f 2, f 3), ?_, ?_⟩
    · funext n
      simp only [polyAdd, polyConst, polySmul, cuspX, cuspY]
      rcases n with _ | _ | _ | _ | n
      · simp
      · simp; exact h1
      · simp
      · simp
      · simp only [show n + 1 + 1 + 1 + 1 ≠ 0 by omega, show n + 1 + 1 + 1 + 1 ≠ 2 by omega,
          show n + 1 + 1 + 1 + 1 ≠ 3 by omega, if_false]
        rw [hf _ (by omega)]; ring
    · rintro ⟨a, b, c⟩ h
      have e0 := congrFun h 0
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      simp [polyAdd, polyConst, polySmul, cuspX, cuspY] at e0 e2 e3
      simp [e0, e2, e3]
  · intro t₁ t₂ h2 h3
    by_cases ht : t₁ = 0
    · subst ht
      have : t₂ ^ 2 = 0 := by rw [← h2]; ring
      exact (pow_eq_zero_iff (by norm_num)).mp this |>.symm
    · have ht2 : t₂ ≠ 0 := by
        intro h0; subst h0; apply ht; simpa using h2
      have : t₁ = t₁ ^ 3 / t₁ ^ 2 := by field_simp
      rw [this, h2, h3]; field_simp
  · intro t₀ ht h
    have h1 : (2 : k) = 0 := by
      have := h.1; rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h ht
    have h2 : (3 : k) = 0 := by
      have := h.2; rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ht
    have : (1 : k) = 0 := by linear_combination h2 - h1
    exact one_ne_zero this
  · exact rep_inj (rep_mul rep_cuspY rep_cuspY) (rep_pow rep_cuspX 3) (by ring)
  · intro d f hf h1
    obtain ⟨p, hp, dp⟩ := rep_exists d f hf
    obtain ⟨P, Q, c, hP, hQ, e⟩ := decomp2 (X ^ 2) (monic_X_pow 2) (natDegree_X_pow 2) d p dp
    have hc : c = 0 := by
      have h := hp 1
      rw [h1, e, coeff_add, coeff_add, coeff_C_mul_X, ← expand_eq_comp_X_pow,
        coeff_expand (by norm_num), show X * X ^ 2 * Q.comp (X ^ 2 : k[X]) = X ^ 3 * Q.comp (X ^ 2) by ring,
        coeff_X_pow_mul'] at h
      simpa using h
    refine ⟨(fun n => P.coeff n, fun n => Q.coeff n), ⟨(rep_deg (rep_coeff P) d).mpr hP,
      (rep_deg (rep_coeff Q) d).mpr hQ, ?_⟩, ?_⟩
    · refine rep_inj hp (rep_add (rep_comp rep_cuspX (rep_coeff P) d hP)
        (rep_mul rep_cuspY (rep_comp rep_cuspX (rep_coeff Q) d hQ))) ?_
      rw [e, hc, C_0]; ring
    · intro pr' h'
      exact decomp_unique _ _ _ _ rep_cuspX rep_cuspY (natDegree_X_pow 2) (by ring) d f _ _
        ⟨(rep_deg (rep_coeff P) d).mpr hP, (rep_deg (rep_coeff Q) d).mpr hQ, by
          refine rep_inj hp (rep_add (rep_comp rep_cuspX (rep_coeff P) d hP)
            (rep_mul rep_cuspY (rep_comp rep_cuspX (rep_coeff Q) d hQ))) ?_
          rw [e, hc, C_0]; ring⟩ h'
  · intro g h hg hh
    simp only [polyMul, finSum]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hg.1, hg.2, hh.1, hh.2]
  · intro a b c
    refine ⟨fun n => if n = 0 then a else if n = 2 then b else if n = 3 then c else 0,
      ⟨fun n hn => ?_, by simp [InCuspRing], by simp, by simp, by simp⟩, ?_⟩
    · simp [show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · rintro f ⟨hf, h1, h0, h2, h3⟩
      funext n
      rcases n with _ | _ | _ | _ | n
      · simpa using h0
      · simp; exact h1
      · simpa using h2
      · simpa using h3
      · simp only [show n + 1 + 1 + 1 + 1 ≠ 0 by omega, show n + 1 + 1 + 1 + 1 ≠ 2 by omega,
          show n + 1 + 1 + 1 + 1 ≠ 3 by omega, if_false]
        exact hf _ (by omega)

lemma part4 : Part4 := by
  intro k _
  refine ⟨?_, fun t => by simp only; ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f ⟨hf, he⟩
    rw [polyEval3, polyEval3] at he
    simp at he
    refine ⟨(f 0, -f 1, f 3), ?_, ?_⟩
    · funext n
      simp only [polyAdd, polyConst, polySmul, nodeU, nodeV]
      rcases n with _ | _ | _ | _ | n
      · simp
      · simp
      · simp; linear_combination -he
      · simp
      · simp only [show n + 1 + 1 + 1 + 1 ≠ 0 by omega, show n + 1 + 1 + 1 + 1 ≠ 2 by omega,
          show n + 1 + 1 + 1 + 1 ≠ 3 by omega, show n + 1 + 1 + 1 + 1 ≠ 1 by omega, if_false]
        rw [hf _ (by omega)]; ring
    · rintro ⟨a, b, c⟩ h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e3 := congrFun h 3
      simp [polyAdd, polyConst, polySmul, nodeU, nodeV] at e0 e1 e3
      simp [e0, e1, e3]
  · intro t₁ t₂
    constructor
    · rintro ⟨h2, h3⟩
      by_cases hu : t₁ ^ 2 - t₁ = 0
      · right
        have hu2 : t₂ * (t₂ - 1) = 0 := by linear_combination -h2 + hu
        have hu1 : t₁ * (t₁ - 1) = 0 := by linear_combination hu
        constructor
        · rcases mul_eq_zero.mp hu1 with h | h
          · exact Or.inl h
          · exact Or.inr (by linear_combination h)
        · rcases mul_eq_zero.mp hu2 with h | h
          · exact Or.inl h
          · exact Or.inr (by linear_combination h)
      · left
        have : (t₁ - t₂) * (t₁ ^ 2 - t₁) = 0 := by linear_combination h3 - t₂ * h2
        rcases mul_eq_zero.mp this with h | h
        · linear_combination h
        · exact absurd h hu
    · rintro (h | ⟨h1 | h1, h2 | h2⟩)
      · subst h; exact ⟨rfl, rfl⟩
      all_goals subst h1; subst h2; norm_num
  · intro t₀ h0 h1 ⟨ha, hb⟩
    have h3 : (3 : k) * t₀ - 2 = 0 := by
      have : t₀ * ((3 : k) * t₀ - 2) = 0 := by linear_combination hb
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h0
      · exact h
    have : (1 : k) = 0 := by linear_combination 3 * ha - 2 * h3
    exact one_ne_zero this
  · exact rep_inj (rep_mul rep_nodeV rep_nodeV)
      (rep_add (rep_mul rep_nodeU rep_nodeV) (rep_pow rep_nodeU 3)) (by ring)
  · intro d f ⟨hf, he⟩
    obtain ⟨p, hp, dp⟩ := rep_exists d f hf
    obtain ⟨P, Q, c, hP, hQ, e⟩ := decomp2 (X ^ 2 - X) monic_u deg_u d p dp
    have hc : c = 0 := by
      rw [rep_eval hp d dp, rep_eval hp d dp, e] at he
      simp at he
      linear_combination he
    have hfe : f = polyAdd (polyComp d (fun n => P.coeff n) nodeU)
        (polyMul nodeV (polyComp d (fun n => Q.coeff n) nodeU)) := by
      refine rep_inj hp (rep_add (rep_comp rep_nodeU (rep_coeff P) d hP)
        (rep_mul rep_nodeV (rep_comp rep_nodeU (rep_coeff Q) d hQ))) ?_
      rw [e, hc, C_0]; ring
    refine ⟨(fun n => P.coeff n, fun n => Q.coeff n), ⟨(rep_deg (rep_coeff P) d).mpr hP,
      (rep_deg (rep_coeff Q) d).mpr hQ, hfe⟩, ?_⟩
    intro pr' h'
    exact decomp_unique _ _ _ _ rep_nodeU rep_nodeV deg_u (by ring) d f _ _
      ⟨(rep_deg (rep_coeff P) d).mpr hP, (rep_deg (rep_coeff Q) d).mpr hQ, hfe⟩ h'
  · intro d₁ d₂ g h ⟨hg, hg0, hg1⟩ ⟨hh, hh0, hh1⟩
    obtain ⟨pg, rg, dg⟩ := rep_exists d₁ g hg
    obtain ⟨ph, rh, dh⟩ := rep_exists d₂ h hh
    rw [rep_eval rg d₁ dg] at hg0 hg1
    rw [rep_eval rh d₂ dh] at hh0 hh1
    have r := rep_mul rg rh
    have dm : (pg * ph).natDegree ≤ d₁ + d₂ := (natDegree_mul_le).trans (by omega)
    have dd : (derivative (pg * ph)).natDegree ≤ d₁ + d₂ :=
      (natDegree_derivative_le _).trans (by omega)
    rw [rep_eval r _ dm, rep_eval (rep_deriv r) _ dd, rep_eval (rep_deriv r) _ dd]
    simp [derivative_mul, hg0, hg1, hh0, hh1]
  · intro a b c
    refine ⟨fun n => if n = 0 then a else if n = 1 then b else if n = 2 then -2 * b - c
      else if n = 3 then c + b else 0, ⟨⟨fun n hn => ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · rw [polyEval3, polyEval3]; simp; ring
    · rw [polyEval3]; simp
    · rw [polyEval3]; simp [polyDeriv]
    · rw [polyEval3]; simp [polyDeriv]; norm_num; ring
    · rintro f ⟨⟨hf, he⟩, h0, h1, h2⟩
      simp only [polyEval3] at he h0 h1 h2
      simp [polyDeriv] at he h0 h1 h2
      have f4 : f 4 = 0 := hf 4 (by norm_num)
      rw [f4] at h2
      norm_num at h2
      funext n
      rcases n with _ | _ | _ | _ | n
      · simpa using h0
      · simpa using h1
      · simp; linear_combination -3 * he - 2 * h1 - h2
      · simp; linear_combination 2 * he + h1 + h2
      · simp only [show n + 1 + 1 + 1 + 1 ≠ 0 by omega, show n + 1 + 1 + 1 + 1 ≠ 2 by omega,
          show n + 1 + 1 + 1 + 1 ≠ 3 by omega, show n + 1 + 1 + 1 + 1 ≠ 1 by omega, if_false]
        exact hf _ (by omega)

end SB360061

theorem OMA.solution : type_of% @OMA.S_mo_360061.main :=
  ⟨SB360061.part1, SB360061.part2, SB360061.part3, SB360061.part4⟩
