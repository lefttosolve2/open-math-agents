import OMAStatements.S_mo_71029
import Mathlib.Tactic

open OMA.S_mo_71029
open AddMonoidAlgebra

namespace OMA.P_mo_71029

abbrev A (K : Type*) [Field K] := AddMonoidAlgebra K (ℚ × ℚ)

variable {K : Type*} [Field K] [CharZero K]

noncomputable def D (w : (ℚ × ℚ) →+ ℚ) (s : ℚ × ℚ) : A K →+ A K where
  toFun F := F.coeff.sum fun e c => single (e + s) ((w e : K) * c)
  map_zero' := by simp [coeff_zero]
  map_add' F G := by
    rw [coeff_add, Finsupp.sum_add_index']
    · intro e
      simp
    · intro e a b
      simp [mul_add, single_add]

@[simp] lemma dsingle (w : (ℚ × ℚ) →+ ℚ) (s e : ℚ × ℚ) (c : K) :
    D w s (single e c) = single (e + s) ((w e : K) * c) := by
  change (single e c).coeff.sum (fun f b => single (f + s) ((w f : K) * b)) = _
  simp [coeff_single, Finsupp.sum_single_index]

abbrev wx : (ℚ × ℚ) →+ ℚ := (RingHom.fst ℚ ℚ).toAddMonoidHom
abbrev wy : (ℚ × ℚ) →+ ℚ := (RingHom.snd ℚ ℚ).toAddMonoidHom

lemma xeq (F : A K) : dX F = D wx (-1, 0) F := by
  unfold dX
  change _ = F.coeff.sum (fun e c => single (e + (-1, 0)) ((wx e : K) * c))
  apply Finsupp.sum_congr
  intro e _
  change single (e.1 - 1, e.2) _ = single (e.1 + -1, e.2 + 0) _
  rw [sub_eq_add_neg, add_zero] <;> rfl

lemma yeq (F : A K) : dY F = D wy (0, -1) F := by
  unfold dY
  change _ = F.coeff.sum (fun e c => single (e + (0, -1)) ((wy e : K) * c))
  apply Finsupp.sum_congr
  intro e _
  change single (e.1, e.2 - 1) _ = single (e.1 + 0, e.2 + -1) _
  rw [sub_eq_add_neg, add_zero] <;> rfl

lemma leib (w : (ℚ × ℚ) →+ ℚ) (s : ℚ × ℚ) (F G : A K) :
    D w s (F * G) = D w s F * G + F * D w s G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simp [add_mul, hF, hH, add_assoc, add_left_comm, add_comm]
  | single e c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add G H hG hH => simp [mul_add, hG, hH, add_assoc, add_left_comm, add_comm]
    | single f b =>
      simp only [single_mul_single, dsingle, map_add, Rat.cast_add]
      rw [show e + s + f = e + f + s by abel, show e + (f + s) = e + f + s by abel,
        ← single_add]
      congr 1
      ring

lemma lx (F G : A K) : dX (F * G) = dX F * G + F * dX G := by
  simpa only [xeq] using leib wx (-1, 0) F G

lemma ly (F G : A K) : dY (F * G) = dY F * G + F * dY G := by
  simpa only [yeq] using leib wy (0, -1) F G

lemma commute (F : A K) : dX (dY F) = dY (dX F) := by
  simp only [xeq, yeq]
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, hF, hG]
  | single e c =>
    simp only [dsingle]
    rw [show e + (0, -1) + (-1, 0) = e + (-1, 0) + (0, -1) by abel]
    change single _ ((e.1 + 0 : ℚ) * ((e.2 : K) * c)) =
      single _ ((e.2 + 0 : ℚ) * ((e.1 : K) * c))
    push_cast
    congr 1
    ring

lemma dcoeff (w : (ℚ × ℚ) →+ ℚ) (s e : ℚ × ℚ) (F : A K) :
    (D w s F).coeff (e + s) = (w e : K) * F.coeff e := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, mul_add]
  | single f c =>
    simp only [dsingle, coeff_single, Finsupp.single_apply, add_right_cancel_iff]
    split_ifs with h
    · subst f
      rfl
    · simp

lemma rx (F : A K) : (dX F).coeff (-1, -1) = 0 := by
  rw [xeq, ← show (0, -1) + (-1, 0) = ((-1, -1) : ℚ × ℚ) by simp [Prod.mk_add_mk], dcoeff]
  change ((0 : ℚ) : K) * _ = _
  simp

lemma ry (F : A K) : (dY F).coeff (-1, -1) = 0 := by
  rw [yeq, ← show (-1, 0) + (0, -1) = ((-1, -1) : ℚ × ℚ) by simp [Prod.mk_add_mk], dcoeff]
  change ((0 : ℚ) : K) * _ = _
  simp

lemma divg (F G : A K) : jac F G = dX (F * dY G) - dY (F * dX G) := by
  rw [jac, lx, ly, commute]
  ring

lemma shift (F G : A K) (c : K) : jac (F - single (0, 0) c) G = jac F G := by
  simp [jac, xeq, yeq, show wx (0, 0) = 0 from rfl, show wy (0, 0) = 0 from rfl]

lemma chain (F G P Q : A K) (h : jac F G = 1)
    (hx : dX Q = P * dX F) (hy : dY Q = P * dY F) :
    P * jac F G = dX (Q * dY G) - dY (Q * dX G) ∧ P.coeff (-1, -1) = 0 := by
  have he : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
    rw [jac, lx, ly, hx, hy, commute]
    ring
  refine ⟨he, ?_⟩
  rw [h, mul_one] at he
  simp [he, rx, ry]

lemma dpow (w : (ℚ × ℚ) →+ ℚ) (s : ℚ × ℚ) (F : A K) (n : ℕ) :
    D w s (F ^ (n + 1)) = (n + 1) • (F ^ n * D w s F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ F (n + 1), leib, ih]
    simp only [nsmul_eq_mul, Nat.cast_succ, pow_succ]
    ring

lemma powers (F G : A K) (h : jac F G = 1) (c : K) (n : ℕ) :
    ((F - single (0, 0) c) ^ n).coeff (-1, -1) = 0 := by
  let H := F - single (0, 0) c
  have hz := (chain H G ((n + 1) • H ^ n) (H ^ (n + 1))
    (by rwa [shift]) (by rw [xeq, xeq, dpow]; simp only [nsmul_eq_mul, mul_assoc])
    (by rw [yeq, yeq, dpow]; simp only [nsmul_eq_mul, mul_assoc])).2
  change (n + 1) • (H ^ n).coeff (-1, -1) = 0 at hz
  rw [nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma jsingle (p q u v : ℚ) (c b : K) :
    jac (single (p, q) c) (single (u, v) b) =
      single (p + u - 1, q + v - 1) (((p : K) * (v : K) - (q : K) * (u : K)) * c * b) := by
  simp only [jac, xeq, yeq, dsingle, single_mul_single, Prod.mk_add_mk]
  change single (p + -1 + (u + 0), q + 0 + (v + -1)) ((p : K) * c * ((v : K) * b)) -
    single (p + 0 + (u + -1), q + -1 + (v + 0)) ((q : K) * c * ((u : K) * b)) = _
  rw [show (p + -1 + (u + 0), q + 0 + (v + -1)) = (p + u - 1, q + v - 1) by
    congr 1 <;> ring,
    show (p + 0 + (u + -1), q + -1 + (v + 0)) = (p + u - 1, q + v - 1) by
      congr 1 <;> ring, ← single_sub]
  congr 1
  ring

lemma diag (p : ℚ) (c : K) (G : A K) : (jac (single (p, p) c) G).coeff 0 = 0 := by
  classical
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, xeq, yeq]
  | add G H hG hH =>
    have he : jac (single (p, p) c) (G + H) =
        jac (single (p, p) c) G + jac (single (p, p) c) H := by
      simp only [jac, xeq, yeq, map_add, mul_add]
      ring
    simp [he, hG, hH]
  | single e b =>
    obtain ⟨u, v⟩ := e
    rw [jsingle, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have hu := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      change p + u - 1 = 0 at hu
      change p + v - 1 = 0 at hv
      have : u = v := by linarith
      simp [this]
    · rfl

lemma mono (p q : ℚ) (c : K) (hc : c ≠ 0) :
    (∃ G : A K, jac (single (p, q) c) G = 1) ↔ p ≠ q := by
  constructor
  · rintro ⟨G, hG⟩ rfl
    have hz := diag p c G
    rw [hG, one_def] at hz
    simpa using hz
  · intro h
    let a : K := ((p : K) * ((1 - q : ℚ) : K) - (q : K) * ((1 - p : ℚ) : K)) * c
    have ha : a ≠ 0 := by
      have he : a = ((p : K) - (q : K)) * c := by
        dsimp [a]
        push_cast
        ring
      rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) hc
    refine ⟨single (1 - p, 1 - q) a⁻¹, ?_⟩
    rw [jsingle, one_def]
    change single (p + (1 - p) - 1, q + (1 - q) - 1) (a * a⁻¹) = single (0, 0) 1
    rw [mul_inv_cancel₀ ha]
    congr 1 <;> ring

end OMA.P_mo_71029

open OMA.P_mo_71029

theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  refine ⟨?_, fun F G P Q => chain F G P Q, fun F G => powers F G, ?_⟩
  · intro K _ _ F G c
    refine ⟨lx F G, ly F G, commute F, rx F, ry F, divg F G, ?_, ?_, shift F G c⟩
    · simp [divg F G, rx, ry]
    · unfold jac
      ring
  · intro K _ _ p q c hc hn
    refine ⟨mono p q c hc, ?_⟩
    constructor
    · intro h a he
      have h1 : a * p = -1 := congrArg Prod.fst he
      have h2 : a * q = -1 := congrArg Prod.snd he
      have ha : a ≠ 0 := by intro ha; simp [ha] at h1
      exact h (mul_left_cancel₀ ha (h1.trans h2.symm))
    · intro h he
      subst q
      have hp : p ≠ 0 := by intro hp; exact hn (by simp [hp])
      apply h (-p⁻¹)
      have hh : -p⁻¹ * p = -1 := by rw [neg_mul, inv_mul_cancel₀ hp]
      rw [hh]

