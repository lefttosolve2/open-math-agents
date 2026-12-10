import OMAStatements.S_mo_322581
import Mathlib

-- Problem: mo-322581
-- Upstream: https://mathoverflow.net/questions/322581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322581

open OMA.S_mo_322581

noncomputable section

abbrev V := List Nat →₀ Int

def B (a : List Nat) : V := Finsupp.single a 1

def enc : CompChain → V
  | [] => 0
  | (k,a) :: c => k • B a + enc c

lemma enc_append (c e : CompChain) : enc (c ++ e) = enc c + enc e := by
  induction c with
  | nil => simp [enc]
  | cons p c ih =>
    rcases p with ⟨k,a⟩
    simp [enc, ih, add_assoc]

lemma enc_scale (k : Int) (c : CompChain) : enc (chainScale k c) = k • enc c := by
  induction c with
  | nil => simp [enc, chainScale]
  | cons p c ih =>
    rcases p with ⟨j,a⟩
    change enc ((k*j,a) :: chainScale k c) = _
    simp [enc, ih, smul_add, mul_smul]

lemma enc_coeff (c : CompChain) (β : List Nat) : enc c β = chainCoeff c β := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    rcases p with ⟨k,a⟩
    simp [enc, chainCoeff, B, Finsupp.single_apply, ih]

def ext (f : List Nat → V) : V →ₗ[Int] V := Finsupp.linearCombination Int f

lemma ext_B (f : List Nat → V) (a : List Nat) : ext f (B a) = f a := by
  simp [ext, B]

lemma by_basis (f g : V →ₗ[Int] V) (h : ∀ a, f (B a) = g (B a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a b
  have e : Finsupp.single a b = b • B a := by simp [B, Finsupp.smul_single]
  rw [e, map_smul, map_smul, h]

def P (a : Nat) : V →ₗ[Int] V := ext (fun l => B (a :: l))
def M (a : Nat) : V →ₗ[Int] V := ext (fun l =>
  match l with | [] => 0 | b :: r => B ((a+b) :: r))
def D : V →ₗ[Int] V := ext (fun l => enc (barDiffSingle l))
def H : V →ₗ[Int] V := ext (fun l => enc (barHomotopySingle l))

lemma P_B (a : Nat) (l : List Nat) : P a (B l) = B (a :: l) := ext_B _ _
lemma M_nil (a : Nat) : M a (B []) = 0 := ext_B _ _
lemma M_cons (a b : Nat) (r : List Nat) : M a (B (b :: r)) = B ((a+b) :: r) := ext_B _ _
lemma D_B (l : List Nat) : D (B l) = enc (barDiffSingle l) := ext_B _ _
lemma H_B (l : List Nat) : H (B l) = enc (barHomotopySingle l) := ext_B _ _

lemma enc_diff (c : CompChain) : enc (barDiff c) = D (enc c) := by
  induction c with
  | nil => simp [enc, barDiff]
  | cons p c ih =>
    rcases p with ⟨k,a⟩
    simp [enc, barDiff, enc_append, enc_scale, ih, D_B]

lemma enc_hom (c : CompChain) : enc (barHomotopy c) = H (enc c) := by
  induction c with
  | nil => simp [enc, barHomotopy]
  | cons p c ih =>
    rcases p with ⟨k,a⟩
    simp [enc, barHomotopy, enc_append, enc_scale, ih, H_B]

lemma alt_next (n : Nat) : altSign (n+1) = -altSign n := by
  unfold altSign
  split <;> split <;> simp_all <;> omega

lemma merge_succ (a : Nat) (r : List Nat) (n : Nat) :
    mergeAt (n+1) (a :: r) = a :: mergeAt n r := by
  cases r with
  | nil => simp [mergeAt]
  | cons b r => simp [mergeAt]

lemma aux_diff (a b : Nat) (r : List Nat) (n : Nat) :
    enc (barDiffAux (a :: b :: r) (n+1)) =
      -B ((a+b) :: r) - P a (enc (barDiffAux (b :: r) n)) := by
  induction n with
  | zero => simp [barDiffAux, enc, mergeAt, altSign]
  | succ n ih =>
    rw [barDiffAux, enc_append, ih, barDiffAux, enc_append]
    simp only [enc, add_zero, map_add, map_smul, P_B, merge_succ]
    rw [alt_next (n+1), neg_smul]
    abel

lemma D_cons (a : Nat) (l : List Nat) :
    D (B (a :: l)) = -M a (B l) - P a (D (B l)) := by
  cases l with
  | nil => simp [D_B, M_nil, barDiffSingle, barDiffAux, enc]
  | cons b r =>
    rw [D_B, D_B, M_cons]
    simpa [barDiffSingle] using aux_diff a b r r.length

lemma D_P (a : Nat) (v : V) : D (P a v) = -M a v - P a (D v) := by
  have h : D.comp (P a) = -M a - (P a).comp D := by
    apply by_basis
    intro l
    simpa [P_B] using D_cons a l
  exact LinearMap.congr_fun h v

lemma M_P (a b : Nat) (v : V) : M a (P b v) = P (a+b) v := by
  have h : (M a).comp (P b) = P (a+b) := by
    apply by_basis
    intro l
    simp [P_B, M_cons]
  exact LinearMap.congr_fun h v

lemma M_M (a b : Nat) (v : V) : M a (M b v) = M (a+b) v := by
  have h : (M a).comp (M b) = M (a+b) := by
    apply by_basis
    intro l
    cases l <;> simp [M_nil, M_cons, Nat.add_assoc]
  exact LinearMap.congr_fun h v

lemma D_sq_B (l : List Nat) : D (D (B l)) = 0 := by
  induction l with
  | nil => simp [D_B, barDiffSingle, barDiffAux, enc]
  | cons a l ih =>
    cases l with
    | nil => simp [D_B, barDiffSingle, barDiffAux, enc]
    | cons b r =>
      rw [← P_B a (b::r), ← P_B b r] at *
      rw [D_P a, map_sub, map_neg, M_P, D_P (a+b), D_P a, ih, map_zero,
        sub_zero, D_P b, map_sub, map_neg, M_M, M_P]
      abel

lemma H_cons (a : Nat) (l : List Nat) :
    H (B (a :: l)) = if a ≥ 2 then - P 1 (P (a-1) (B l)) else 0 := by
  rw [H_B]
  simp [barHomotopySingle, P_B]
  split <;> simp [enc]

lemma H_P (a : Nat) (v : V) :
    H (P a v) = if a ≥ 2 then - P 1 (P (a-1) v) else 0 := by
  split
  next ha =>
    have h : H.comp (P a) = - (P 1).comp (P (a-1)) := by
      apply by_basis
      intro l
      simp [P_B, H_cons, ha]
    exact LinearMap.congr_fun h v
  next ha =>
    have h : H.comp (P a) = 0 := by
      apply by_basis
      intro l
      simp [P_B, H_cons, ha]
    exact LinearMap.congr_fun h v

lemma H_M (a : Nat) (ha : a ≥ 2) (v : V) :
    H (M a v) = - P 1 (M (a-1) v) := by
  have h : H.comp (M a) = -(P 1).comp (M (a-1)) := by
    apply by_basis
    intro l
    cases l with
    | nil => simp [M_nil]
    | cons b r =>
      have hb : a + b ≥ 2 := by omega
      have he : a+b-1 = a-1+b := by omega
      simp [M_cons, H_cons, hb, he, P_B]
  exact LinearMap.congr_fun h v

lemma contract_B (m : Nat) (hm : m ≥ 2) (l : List Nat) (hl : IsComp m l) :
    D (H (B l)) + H (D (B l)) = B l := by
  cases l with
  | nil => simp [IsComp, listSum] at hl; omega
  | cons a r =>
    have ha : a ≥ 1 := hl.1 a (by simp)
    rw [← P_B a r]
    by_cases h : a ≥ 2
    · rw [H_P, if_pos h, map_neg, D_P 1, M_P, D_P (a-1),
        D_P a]
      simp only [map_sub, map_neg]
      rw [H_M a h, H_P, if_pos h]
      have he : 1+(a-1) = a := by omega
      rw [he]
      abel
    · have h1 : a = 1 := by omega
      subst a
      cases r with
      | nil => simp [IsComp, listSum] at hl; omega
      | cons b r =>
        have hb : b ≥ 1 := hl.1 b (by simp)
        have hab : 1+b ≥ 2 := by omega
        have he : 1+b-1=b := by omega
        rw [H_P, if_neg (by omega), map_zero, zero_add, D_P, map_sub, map_neg,
          H_P, if_neg (by omega), sub_zero, M_cons, H_cons, if_pos hab, he, neg_neg, P_B]

end

end OMA.Aux_mo_322581

namespace OMA.Aux_mo_322581

open OMA.S_mo_322581

lemma left_zero (C : ChainComplex) (x : C.E) : C.add C.zero x = x := by
  have hx : x = C.add C.zero (C.neg (C.neg x)) := by
    rw [← C.add_neg x, C.add_assoc, C.add_neg, C.add_zero]
  calc
    C.add C.zero x = C.add C.zero (C.add C.zero (C.neg (C.neg x))) :=
      congrArg (C.add C.zero) hx
    _ = C.add C.zero (C.neg (C.neg x)) := by rw [← C.add_assoc, C.add_zero]
    _ = x := hx.symm

lemma cancel_right (C : ChainComplex) {a b c : C.E}
    (h : C.add a c = C.add b c) : a = b := by
  have h' := congrArg (fun t => C.add t (C.neg c)) h
  simpa only [C.add_assoc, C.add_neg, C.add_zero] using h'

lemma left_neg (C : ChainComplex) (x : C.E) : C.add (C.neg x) x = C.zero := by
  apply cancel_right C (c := C.neg x)
  rw [C.add_assoc, C.add_neg, C.add_zero, left_zero]

lemma neg_zero (C : ChainComplex) : C.neg C.zero = C.zero := by
  rw [← left_zero C (C.neg C.zero), C.add_neg]

lemma dec_acyclic (C : ChainComplex) (N : Nat) (F : FiniteDecFilt C N)
    (h : GrAcyclic F) : ∀ x : C.E, C.d x = C.zero → ∃ y : C.E, x = C.d y := by
  have step : ∀ k l : Nat, l + k = N →
      ∀ x : C.E, F.mem l x → C.d x = C.zero → ∃ y : C.E, x = C.d y := by
    intro k
    induction k with
    | zero =>
      intro l hl x hx _
      have he : l = N := by omega
      subst l
      exact ⟨C.zero, (F.bot_eq x hx).trans C.d_zero.symm⟩
    | succ k ih =>
      intro l hl x hx hd
      obtain ⟨y, _, hy⟩ := h l (by omega) x hx (hd.symm ▸ F.zero_mem (l+1))
      have hc : C.d (C.add x (C.neg (C.d y))) = C.zero := by
        rw [C.d_add, C.d_neg, hd, C.d_sq, neg_zero, C.add_zero]
      obtain ⟨z, hz⟩ := ih (l+1) (by omega) _ hy hc
      refine ⟨C.add z y, ?_⟩
      rw [C.d_add, ← hz, C.add_assoc, left_neg, C.add_zero]
  exact fun x hx => step N 0 (by omega) x (F.top_eq x) hx

lemma one_comp (a : List Nat) : IsComp 1 a ↔ a = [1] := by
  constructor
  · intro h
    cases a with
    | nil => simp [IsComp, listSum] at h
    | cons b r =>
      have hb := h.1 b (by simp)
      have hs := h.2
      change b + listSum r = 1 at hs
      have h1 : b = 1 := by omega
      have hr : listSum r = 0 := by omega
      cases r with
      | nil => simp [h1]
      | cons c r =>
        have hc := h.1 c (by simp)
        change c + listSum r = 0 at hr
        omega
  · rintro rfl
    simp [IsComp, listSum]

lemma length_bound (a : List Nat) (h : ∀ x ∈ a, x ≥ 1) :
    a.length ≤ listSum a := by
  induction a with
  | nil => simp [listSum]
  | cons b r ih =>
    have hb := h b (by simp)
    have hr := ih (fun c hc => h c (by simp [hc]))
    simp only [List.length_cons, listSum]
    omega

lemma inc_monotone (C : ChainComplex) (F : ExhaustiveIncFilt C)
    (a b : Nat) (hab : a ≤ b) (x : C.E) (hx : F.mem a x) : F.mem b x := by
  induction b, hab using Nat.le_induction with
  | base => exact hx
  | succ n hn ih => exact F.monotone n x ih

lemma inc_qiso (C D : ChainComplex) (f : ChainMap C D)
    (FC : ExhaustiveIncFilt C) (FD : ExhaustiveIncFilt D)
    (h : ∀ p, StageQuasiIso f FC FD p) : IsQuasiIso f := by
  constructor
  · intro y hy
    obtain ⟨p, hp⟩ := FD.exhaustive y
    obtain ⟨x, _, hx, z, _, hz⟩ := (h p).1 y hp hy
    exact ⟨x, hx, z, hz⟩
  · intro x hx hboundary
    obtain ⟨z, hz⟩ := hboundary
    obtain ⟨p, hp⟩ := FC.exhaustive x
    obtain ⟨q, hq⟩ := FD.exhaustive z
    obtain ⟨w, _, hw⟩ := (h (max p q)).2 x
      (inc_monotone C FC p _ (le_max_left _ _) x hp) hx
      ⟨z, inc_monotone D FD q _ (le_max_right _ _) z hq, hz⟩
    exact ⟨w, hw⟩

end OMA.Aux_mo_322581

open OMA.S_mo_322581 OMA.Aux_mo_322581 in
theorem OMA.solution : type_of% @OMA.S_mo_322581.main := by
  refine ⟨?_, ⟨one_comp, ?_, ?_⟩, ⟨dec_acyclic, ?_, inc_qiso⟩⟩
  · intro n hn
    have h : 1 ≥ 1 ∧ n-1 ≥ 1 ∧ 1+(n-1) = n := by omega
    simp [grDeconcatCoeff, deconcatCoeff, h]
  · intro m hm a ha b
    rw [← enc_coeff, ← enc_coeff, enc_append, enc_diff, enc_hom,
      ← H_B, ← D_B, contract_B m hm a ha]
    simp [enc]
  · intro a b
    rw [← enc_coeff, enc_diff, ← D_B, D_sq_B]
    rfl
  · intro m a ha
    rw [← ha.2]
    exact length_bound a ha.1
