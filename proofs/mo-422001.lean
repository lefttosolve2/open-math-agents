import OMAStatements.S_mo_422001
import Mathlib
-- Credit: @pankajarm

namespace OMA.X171w3C

open OMA.S_mo_422001

section
variable {K : Type*}

@[simp] lemma m00 (a b c d : K) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma m01 (a b c d : K) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma m10 (a b c d : K) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma m11 (a b c d : K) : mat2 a b c d 1 1 = d := rfl

lemma mat2_eta (M : Matrix (Fin 2) (Fin 2) K) : M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mat2_eq_iff (a b c d e f g h : K) :
    mat2 a b c d = mat2 e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro H
    exact ⟨by simpa using congrFun (congrFun H 0) 0, by simpa using congrFun (congrFun H 0) 1,
      by simpa using congrFun (congrFun H 1) 0, by simpa using congrFun (congrFun H 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma mat2_mul [Ring K] (a b c d e f g h : K) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mat2_neg [Ring K] (a b c d : K) : -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mat2_one [Ring K] : (1 : Matrix (Fin 2) (Fin 2) K) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end

section P1
variable {K : Type*} [Field K]

lemma p1 (t u a z : K) (ht : t ≠ 0) (hu0 : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hu : u ^ 2 = 1 + t ^ 2) :
      det2 (fgEdge t) = 1 ∧
      fgEdge t * fgEdge t = -1 ∧
      det2 (fgRight : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      det2 (fgLeft : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgRight = 1 ∧
      (fgRight : Matrix (Fin 2) (Fin 2) K) * fgLeft = 1 ∧
      (fgRight : Matrix (Fin 2) (Fin 2) K) * fgRight * fgRight = -1 ∧
      (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgLeft * fgLeft = -1 ∧
      fgStepLeft t = mat2 t t 0 t⁻¹ ∧
      fgStepRight t = mat2 t 0 t⁻¹ t⁻¹ ∧
      fgDiag u⁻¹ * fgRight * fgEdge t⁻¹ * fgRight * fgDiag (t / u) = -fgRight ∧
      fgDiag (u / t) * fgLeft * fgEdge t⁻¹ * fgLeft * fgDiag u = fgLeft ∧
      fgEdge (a * z) = fgDiag z * fgEdge a ∧
      fgEdge (a * z) = fgEdge a * fgDiag z⁻¹ := by
  simp only [det2, fgEdge, fgRight, fgLeft, fgDiag, fgStepLeft, fgStepRight, mat2_mul, mat2_neg,
    mat2_one, mat2_eq_iff, m00, m01, m10, m11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try refine ⟨?_, ?_, ?_, ?_⟩) <;> field_simp <;> ring_nf <;>
    first | done | linear_combination t * hu | linear_combination (-t) * hu

end P1

section P2
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma cuff_form (ts : List K) (hpos : ∀ t ∈ ts, 0 < t) :
    0 < ts.prod ∧ ∃ m : K, 0 ≤ m ∧ (ts ≠ [] → 0 < m) ∧
      cuffMonodromy ts = mat2 ts.prod m 0 ts.prod⁻¹ := by
  induction ts with
  | nil => exact ⟨by simp, 0, le_rfl, fun h => absurd rfl h, by simp [cuffMonodromy, mat2_one]⟩
  | cons t ts ih =>
    have ht : 0 < t := hpos t (by simp)
    obtain ⟨hP, m, hm, -, hM⟩ := ih (fun x hx => hpos x (by simp [hx]))
    refine ⟨by simpa using mul_pos ht hP, t * m + t * ts.prod⁻¹, by positivity, fun _ => by positivity, ?_⟩
    rw [cuffMonodromy, hM, fgStepLeft, fgEdge, fgLeft, mat2_mul, mat2_mul, List.prod_cons,
      mat2_eq_iff]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [mul_inv]; ring

lemma p2 (ts : List K) (hne : ts ≠ []) (hpos : ∀ t ∈ ts, 0 < t) :
      let M := cuffMonodromy ts
      let Λ := ts.prod
      det2 M = 1 ∧
      M 0 0 = Λ ∧
      M 1 1 = Λ⁻¹ ∧
      M 1 0 = 0 ∧
      0 < M 0 1 ∧
      tr2 M = Λ + Λ⁻¹ ∧
      (Λ ≠ 1 → 2 < tr2 M) := by
  obtain ⟨hP, m, -, hm, hM⟩ := cuff_form ts hpos
  intro M Λ
  have hM' : M = mat2 Λ m 0 Λ⁻¹ := hM
  have hΛ : 0 < Λ := hP
  rw [hM']
  simp only [det2, tr2, m00, m01, m10, m11]
  refine ⟨by field_simp; ring, trivial, trivial, trivial, hm hne, trivial, ?_⟩
  intro h1
  have h2 : 0 < (Λ - 1) ^ 2 := by
    have : Λ - 1 ≠ 0 := sub_ne_zero.mpr h1
    positivity
  have : Λ + Λ⁻¹ - 2 = (Λ - 1) ^ 2 / Λ := by field_simp; ring
  have : 0 < (Λ - 1) ^ 2 / Λ := div_pos h2 hΛ
  linarith

end P2

section P3
variable {K : Type*} [Field K]

lemma centr (Λ : K) (h0 : Λ ≠ 0) (h1 : Λ ^ 2 ≠ 1) (C : Matrix (Fin 2) (Fin 2) K) :
    (det2 C = 1 ∧ C * fgDiag Λ = fgDiag Λ * C) ↔ ∃ s : K, s ≠ 0 ∧ C = fgDiag s := by
  rw [mat2_eta C]
  generalize C 0 0 = p, C 0 1 = q, C 1 0 = r, C 1 1 = w
  simp only [det2, fgDiag, mat2_mul, mat2_eq_iff, m00, m01, m10, m11]
  have h2 : Λ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
  constructor
  · rintro ⟨hd, -, hq, hr, -⟩
    have hq' : q = 0 := by
      have : q * (Λ ^ 2 - 1) = 0 := by
        field_simp at hq; linear_combination (-1 : K) * hq
      simpa [h2] using this
    have hr' : r = 0 := by
      have : r * (Λ ^ 2 - 1) = 0 := by
        field_simp at hr; linear_combination hr
      simpa [h2] using this
    subst hq' hr'
    have hp : p ≠ 0 := by rintro rfl; simp at hd
    refine ⟨p, hp, rfl, rfl, rfl, ?_⟩
    field_simp; linear_combination hd
  · rintro ⟨s, hs, rfl, rfl, rfl, rfl⟩
    refine ⟨by field_simp; ring, by ring, by ring, by ring, by ring⟩

lemma glue (Λ : K) (h0 : Λ ≠ 0) (h1 : Λ ^ 2 ≠ 1) (u₁ u₂ s s₁ s₂ : K) (hs : s ≠ 0)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
        let M₁ := mat2 Λ u₁ 0 Λ⁻¹
        let M₂ := mat2 Λ u₂ 0 Λ⁻¹
        let U₁ := cuffDiag Λ u₁
        let G := cuffGlue Λ u₁ u₂ s
        det2 U₁ = 1 ∧
        inv2 U₁ * M₁ * U₁ = fgDiag Λ ∧
        det2 G = 1 ∧
        inv2 G * M₁ * G = M₂ ∧
        cuffGlue Λ u₁ u₂ (s₁ * s₂) =
          (U₁ * fgDiag s₁ * inv2 U₁) * cuffGlue Λ u₁ u₂ s₂ := by
  intro M₁ M₂ U₁ G
  have h2 : Λ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : Λ - Λ⁻¹ ≠ 0 := by
    intro h; apply h2; field_simp at h; linear_combination h
  simp only [M₁, M₂, U₁, G, det2, inv2, cuffGlue, cuffDiag, fgDiag, mat2_mul, mat2_eq_iff,
    m00, m01, m10, m11]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> field_simp <;> ring

lemma p3 (Λ : K) (h0 : Λ ≠ 0) (h1 : Λ ^ 2 ≠ 1) :
      (∀ C : Matrix (Fin 2) (Fin 2) K,
        (det2 C = 1 ∧ C * fgDiag Λ = fgDiag Λ * C) ↔
        ∃ s : K, s ≠ 0 ∧ C = fgDiag s) ∧
      (∀ u₁ u₂ s s₁ s₂ : K, s ≠ 0 → s₁ ≠ 0 → s₂ ≠ 0 →
        let M₁ := mat2 Λ u₁ 0 Λ⁻¹
        let M₂ := mat2 Λ u₂ 0 Λ⁻¹
        let U₁ := cuffDiag Λ u₁
        let G := cuffGlue Λ u₁ u₂ s
        det2 U₁ = 1 ∧
        inv2 U₁ * M₁ * U₁ = fgDiag Λ ∧
        det2 G = 1 ∧
        inv2 G * M₁ * G = M₂ ∧
        cuffGlue Λ u₁ u₂ (s₁ * s₂) =
          (U₁ * fgDiag s₁ * inv2 U₁) * cuffGlue Λ u₁ u₂ s₂) :=
  ⟨centr Λ h0 h1, glue Λ h0 h1⟩

end P3

section P4
variable {K : Type*} [Field K]

lemma torus (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      det2 (fgTorusA a b) = 1 ∧
      det2 (fgTorusB b c) = 1 ∧
      tr2 (fgTorusA a b) = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ ∧
      tr2 (fgTorusB b c) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ ∧
      tr2 (fgTorusA a b * inv2 (fgTorusB b c)) = a * c + c * a⁻¹ + c⁻¹ * a⁻¹ ∧
      tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) =
        -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) ∧
      tr2 (fgTorusA a b) ^ 2 + tr2 (fgTorusB b c) ^ 2 +
          tr2 (fgTorusA a b * inv2 (fgTorusB b c)) ^ 2 -
          tr2 (fgTorusA a b) * tr2 (fgTorusB b c) * tr2 (fgTorusA a b * inv2 (fgTorusB b c)) =
        2 + tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) := by
  simp only [fgTorusA, fgTorusB, fgRight, fgLeft, fgEdge, det2, tr2, inv2, mat2_mul, mat2_neg,
    m00, m01, m10, m11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma fn (Λ Lb κ s : K) (h0 : Λ ≠ 0) (h1 : Λ ^ 2 ≠ 1) (hL : Lb ≠ 0) (hs : s ≠ 0)
    (hκ : κ ^ 2 = (Λ - Λ⁻¹) ^ 2 + (Lb + Lb⁻¹) ^ 2) :
        det2 (fgDiag Λ) = 1 ∧
        det2 (fnTorusB Λ Lb κ s) = 1 ∧
        tr2 (fgDiag Λ) = Λ + Λ⁻¹ ∧
        tr2 (fnTorusB Λ Lb κ s) = κ / (Λ - Λ⁻¹) * (s + s⁻¹) ∧
        tr2 (fgDiag Λ * fnTorusB Λ Lb κ s * inv2 (fgDiag Λ) * inv2 (fnTorusB Λ Lb κ s)) =
          -(Lb ^ 2 + (Lb ^ 2)⁻¹) := by
  have h2 : Λ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : Λ - Λ⁻¹ ≠ 0 := by
    intro h; apply h2; field_simp at h; linear_combination h
  simp only [fnTorusB, fgDiag, det2, tr2, inv2, mat2_mul, m00, m01, m10, m11]
  have hκ' : κ ^ 2 * Λ ^ 2 * Lb ^ 2 = (Λ ^ 2 - 1) ^ 2 * Lb ^ 2 + Λ ^ 2 * (Lb ^ 2 + 1) ^ 2 := by
    rw [hκ]; field_simp
  refine ⟨?_, ?_, trivial, ?_, ?_⟩
  · simp [h0]
  · field_simp; linear_combination hκ'
  · field_simp
  · field_simp; linear_combination (2 * s ^ 2) * hκ'

end P4

end OMA.X171w3C

theorem OMA.solution : type_of% @OMA.S_mo_422001.main := by
  refine ⟨fun t u a z ht hu0 ha hz hu => OMA.X171w3C.p1 t u a z ht hu0 ha hz hu,
    fun ts hne hpos => OMA.X171w3C.p2 ts hne hpos,
    fun Λ h0 h1 => OMA.X171w3C.p3 Λ h0 h1, ?_⟩
  intro K _ a b c ha hb hc
  obtain ⟨d1, d2, t1, t2, t3, t4, t5⟩ := OMA.X171w3C.torus a b c ha hb hc
  refine ⟨d1, d2, t1, t2, t3, t4, t5, ?_⟩
  intro Λ Lb κ s h0 h1 hL hs hκ
  obtain ⟨e1, e2, e3, e4, e5⟩ := OMA.X171w3C.fn Λ Lb κ s h0 h1 hL hs hκ
  refine ⟨e1, e2, e3, e4, e5, ?_⟩
  intro hLb hA hB
  refine ⟨?_, ?_, ?_⟩
  · show OMA.S_mo_422001.tr2 (OMA.S_mo_422001.fgDiag Λ) = _
    rw [e3, hA, t1]
  · show OMA.S_mo_422001.tr2 (OMA.S_mo_422001.fnTorusB Λ Lb κ s) = _
    rw [e4, hB, t2]
  · rw [e5, t4, hLb]
