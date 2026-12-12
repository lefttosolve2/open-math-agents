import OMAStatements.S_mo_185823
import Mathlib

namespace OMA.MO185823

open OMA.S_mo_185823

open OMA.S_mo_185823

theorem comm_inv {M : Type} [Ring M] (u r a : M) (h1 : u * r = 1) (h2 : r * u = 1)
    (h : u * a = a * u) : r * a = a * r := by
  have e1 : r * a = r * (a * u) * r := by
    rw [mul_assoc, mul_assoc, h1, mul_one]
  have e2 : r * (u * a) * r = a * r := by
    rw [← mul_assoc, h2, one_mul]
  rw [e1, ← h, e2]

theorem part1 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (s t : F) (A Rs Rt : 𝒜) (hs : isResolvent ι s A Rs) (ht : isResolvent ι t A Rt) :
    Rs - Rt = ι (t - s) * (Rs * Rt) ∧ Rs * Rt = Rt * Rs := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  constructor
  · have e1 : Rs * (ι t - ι s) * Rt = Rs * ((ι t - A) * Rt) - Rs * (ι s - A) * Rt := by
      noncomm_ring
    rw [ht1, hs2, mul_one, one_mul] at e1
    rw [← e1, ← hsub t s, ← hc (t - s) Rs, mul_assoc]
  · have hA : Rs * A = A * Rs := by
      apply comm_inv (ι s - A) Rs A hs1 hs2
      rw [sub_mul, mul_sub, hc s A]
    have hu : (ι t - A) * Rs = Rs * (ι t - A) := by
      rw [sub_mul, mul_sub, hc t Rs, hA]
    exact (comm_inv (ι t - A) Rt Rs ht1 ht2 hu).symm

theorem part2 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (s : F) (A B RsA RsB : 𝒜)
    (hA : isResolvent ι s A RsA) (hB : isResolvent ι s B RsB) :
    RsA - RsB = RsA * (A - B) * RsB ∧ RsA - RsB = RsB * (A - B) * RsA := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  constructor
  · have e : RsA * (A - B) * RsB = RsA * ((ι s - B) * RsB) - RsA * (ι s - A) * RsB := by
      noncomm_ring
    rw [hB1, hA2, mul_one, one_mul] at e
    exact e.symm
  · have e : RsB * (A - B) * RsA = RsB * (ι s - B) * RsA - RsB * ((ι s - A) * RsA) := by
      noncomm_ring
    rw [hB2, hA1, mul_one, one_mul] at e
    exact e.symm

theorem part3 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (R : F → 𝒜) (s₀ : F) (B : 𝒜)
    (hres : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s, R s₀ * R s = R s * R s₀) (h1 : R s₀ * B = 1) (h2 : B * R s₀ = 1) (s : F) :
    isResolvent ι s (ι s₀ - B) (R s) := by
  have h := hres s₀ s
  have k1 : ι (s - s₀) * R s = 1 - B * R s := by
    have e : B * (R s₀ - R s) = ι (s - s₀) * (B * R s₀ * R s) := by
      rw [h, ← mul_assoc, ← hc (s - s₀) B, mul_assoc, mul_assoc]
    rw [h2, one_mul, mul_sub, h2] at e
    exact e.symm
  have k2 : R s * ι (s - s₀) = 1 - R s * B := by
    have e : (R s₀ - R s) * B = ι (s - s₀) * (R s * (R s₀ * B)) := by
      rw [h, hcomm s, mul_assoc, mul_assoc]
    rw [h1, mul_one, sub_mul, h1, hc] at e
    exact e.symm
  show (ι s - (ι s₀ - B)) * R s = 1 ∧ R s * (ι s - (ι s₀ - B)) = 1
  constructor
  · have e : (ι s - (ι s₀ - B)) * R s = (ι s - ι s₀) * R s + B * R s := by noncomm_ring
    rw [e, ← hsub, k1, sub_add_cancel]
  · have e : R s * (ι s - (ι s₀ - B)) = R s * (ι s - ι s₀) + R s * B := by noncomm_ring
    rw [e, ← hsub, k2, sub_add_cancel]

theorem keyA {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜)
    (hres : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s t, R s * R t = R t * R s) (s t : F) (x : 𝒜) :
    R s * x = R t * x + ι (t - s) * (R t * (R s * x)) := by
  have h := hres s t
  rw [hcomm s t] at h
  have e : R s = R t + ι (t - s) * (R t * R s) := by
    rw [← h]
    abel
  calc R s * x = (R t + ι (t - s) * (R t * R s)) * x := by rw [← e]
    _ = R t * x + ι (t - s) * (R t * (R s * x)) := by noncomm_ring

theorem part4 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜)
    (hc : ∀ c x, ι c * x = x * ι c)
    (hres : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s t, R s * R t = R t * R s) :
    (∀ s t : F, ∀ x : 𝒜, R s * x = 0 ↔ R t * x = 0) ∧
    (∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) ↔ (∃ x : 𝒜, R t * x = y)) := by
  have ker : ∀ s t : F, ∀ x : 𝒜, R s * x = 0 → R t * x = 0 := by
    intro s t x h
    have a := keyA ι R hres hcomm s t x
    rw [h, mul_zero, mul_zero, add_zero] at a
    exact a.symm
  have ran : ∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) → (∃ x : 𝒜, R t * x = y) := by
    rintro s t y ⟨x, rfl⟩
    refine ⟨x + ι (t - s) * (R s * x), ?_⟩
    have a := keyA ι R hres hcomm s t x
    rw [mul_add, ← mul_assoc (R t), ← hc (t - s) (R t), mul_assoc (ι (t - s))]
    exact a.symm
  exact ⟨fun s t x => ⟨ker s t x, ker t s x⟩, fun s t y => ⟨ran s t y, ran t s y⟩⟩

theorem part5 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (h1 : ι 1 = 1)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hc : ∀ c x, ι c * x = x * ι c) (s lam mu : F) (A Rs v g : 𝒜)
    (hs : isResolvent ι s A Rs) :
    (A * v = ι lam * v → s ≠ lam → Rs * v = ι (s - lam)⁻¹ * v) ∧
    (Rs * v = ι mu * v → mu ≠ 0 → A * v = ι (s - mu⁻¹) * v) ∧
    (g * A = A * g → (∀ c, g * ι c = ι c * g) → g * Rs = Rs * g) := by
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro hAv hne
    have hc0 : s - lam ≠ 0 := sub_ne_zero.mpr hne
    have e1 : (ι s - A) * v = ι (s - lam) * v := by
      rw [sub_mul, hAv, ← sub_mul, ← hsub]
    have e2 : ι (s - lam) * (Rs * v) = v := by
      rw [← mul_assoc, hc (s - lam) Rs, mul_assoc, ← e1, ← mul_assoc, hs2, one_mul]
    have e3 : ι (s - lam)⁻¹ * (ι (s - lam) * (Rs * v)) = Rs * v := by
      rw [← mul_assoc, ← hmul, inv_mul_cancel₀ hc0, h1, one_mul]
    rw [← e3, e2]
  · intro hRv hmu
    have e1 : ι mu * ((ι s - A) * v) = v := by
      rw [← mul_assoc, hc mu (ι s - A), mul_assoc, ← hRv, ← mul_assoc, hs1, one_mul]
    have e2 : ι mu⁻¹ * (ι mu * ((ι s - A) * v)) = (ι s - A) * v := by
      rw [← mul_assoc, ← hmul, inv_mul_cancel₀ hmu, h1, one_mul]
    rw [e1] at e2
    rw [hsub, sub_mul, e2, sub_mul]
    abel
  · intro hgA hgι
    have hu : (ι s - A) * g = g * (ι s - A) := by
      rw [sub_mul, mul_sub, hgι s, hgA]
    exact (comm_inv (ι s - A) Rs g hs1 hs2 hu).symm

theorem neu1 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (h1 : ι 1 = 1)
    (hmul : ∀ a b, ι (a * b) = ι a * ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (s : F) (A : 𝒜) (hs0 : s ≠ 0) (n : ℕ) :
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n := by
  induction n with
  | zero =>
    show (ι s - A) * 0 = 1 - ι (s⁻¹ ^ 0) * A ^ 0
    rw [mul_zero, pow_zero, pow_zero, h1, mul_one, sub_self]
  | succ n ih =>
    show (ι s - A) * (neumannSum ι s A n + ι (s⁻¹ ^ (n + 1)) * A ^ n) =
      1 - ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1)
    have hs' : s * s⁻¹ ^ (n + 1) = s⁻¹ ^ n := by
      rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    have e1 : ι s * (ι (s⁻¹ ^ (n + 1)) * A ^ n) = ι (s⁻¹ ^ n) * A ^ n := by
      rw [← mul_assoc, ← hmul, hs']
    have e2 : A * (ι (s⁻¹ ^ (n + 1)) * A ^ n) = ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1) := by
      rw [← mul_assoc, ← hc (s⁻¹ ^ (n + 1)) A, mul_assoc, ← pow_succ']
    rw [mul_add, ih, sub_mul, e1, e2]
    abel

theorem part6 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (h1 : ι 1 = 1)
    (hmul : ∀ a b, ι (a * b) = ι a * ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (s : F) (A Rs : 𝒜) (n : ℕ) (hs0 : s ≠ 0) (hs : isResolvent ι s A Rs) :
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
    Rs = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs) := by
  obtain ⟨hs1, hs2⟩ := hs
  have n1 := neu1 ι h1 hmul hc s A hs0 n
  refine ⟨n1, ?_⟩
  have hRA : Rs * A = A * Rs := by
    apply comm_inv (ι s - A) Rs A hs1 hs2
    rw [sub_mul, mul_sub, hc s A]
  have hRAn : Rs * A ^ n = A ^ n * Rs :=
    (Commute.pow_right (show Commute Rs A from hRA) n).eq
  have e : Rs * ((ι s - A) * neumannSum ι s A n) = Rs * (1 - ι (s⁻¹ ^ n) * A ^ n) := by
    rw [n1]
  rw [← mul_assoc, hs2, one_mul, mul_sub, mul_one, ← mul_assoc, ← hc (s⁻¹ ^ n) Rs, mul_assoc,
    hRAn] at e
  rw [e, sub_add_cancel]

theorem cay {M : Type} [Ring M] (J A Rm S : M) (hJA : J * A = A * J)
    (m1 : (-J - A) * Rm = 1) (m2 : Rm * (-J - A) = 1) (p1 : (J - A) * S = 1)
    (p2 : S * (J - A) = 1) :
    (A - J) * (-Rm) * (-S * (A + J)) = 1 ∧ -S * (A + J) * ((A - J) * (-Rm)) = 1 := by
  have c1 : (-J - A) * (J - A) = (J - A) * (-J - A) := by
    have l : (-J - A) * (J - A) = -(J * J) + J * A - A * J + A * A := by noncomm_ring
    have r : (J - A) * (-J - A) = -(J * J) - J * A + A * J + A * A := by noncomm_ring
    rw [l, r, hJA]
    abel
  have hRm : Rm * (J - A) = (J - A) * Rm := comm_inv (-J - A) Rm (J - A) m1 m2 c1
  constructor
  · have a1 : (A - J) * (-Rm) * (-S * (A + J)) = (J - A) * Rm * S * (-J - A) := by
      noncomm_ring
    have a2 : (J - A) * Rm * S * (-J - A) = Rm * ((J - A) * S) * (-J - A) := by
      rw [← hRm]
      noncomm_ring
    rw [a1, a2, p1, mul_one, m2]
  · have b1 : -S * (A + J) * ((A - J) * (-Rm)) = S * ((-J - A) * (J - A)) * Rm := by
      noncomm_ring
    have b2 : S * ((J - A) * (-J - A)) * Rm = S * (J - A) * ((-J - A) * Rm) := by
      noncomm_ring
    rw [b1, c1, b2, p2, m1, mul_one]

theorem part7 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (cj : F → F) (st : 𝒜 → 𝒜)
    (hneg : ∀ a, ι (-a) = -ι a) (hc : ∀ c x, ι c * x = x * ι c) (hst1 : st 1 = 1)
    (hstm : ∀ x y, st (x * y) = st y * st x) (hsts : ∀ x y, st (x - y) = st x - st y)
    (hstn : ∀ x, st (-x) = -st x) (hsti : ∀ c, st (ι c) = ι (cj c))
    (i : F) (A Rm : 𝒜) (hci : cj i = -i) (hsA : st A = A)
    (hres : isResolvent ι (-i) A Rm) :
    cayleyTransform ι i A Rm * st (cayleyTransform ι i A Rm) = 1 ∧
    st (cayleyTransform ι i A Rm) * cayleyTransform ι i A Rm = 1 := by
  obtain ⟨m1, m2⟩ := hres
  rw [hneg] at m1 m2
  have starJ : st (ι i) = -ι i := by
    rw [hsti, hci, hneg]
  have sx : st (-ι i - A) = ι i - A := by
    rw [hsts, hstn, starJ, neg_neg, hsA]
  have p2 : st Rm * (ι i - A) = 1 := by
    have t := congrArg st m1
    rw [hstm, sx, hst1] at t
    exact t
  have p1 : (ι i - A) * st Rm = 1 := by
    have t := congrArg st m2
    rw [hstm, sx, hst1] at t
    exact t
  have su : st (cayleyTransform ι i A Rm) = -st Rm * (A + ι i) := by
    show st ((A - ι i) * -Rm) = -st Rm * (A + ι i)
    rw [hstm, hstn, hsts, hsA, starJ, sub_neg_eq_add]
  show (A - ι i) * -Rm * st (cayleyTransform ι i A Rm) = 1 ∧
    st (cayleyTransform ι i A Rm) * ((A - ι i) * -Rm) = 1
  rw [su]
  exact cay (ι i) A Rm (st Rm) (hc i A) m1 m2 p1 p2

theorem main' : 
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s t : F) (A Rs Rt : 𝒜),
        isResolvent ι s A Rs → isResolvent ι t A Rt →
        Rs - Rt = ι (t - s) * (Rs * Rt) ∧ Rs * Rt = Rt * Rs) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
      (s : F) (A B RsA RsB : 𝒜),
      isResolvent ι s A RsA → isResolvent ι s B RsB →
      RsA - RsB = RsA * (A - B) * RsB ∧ RsA - RsB = RsB * (A - B) * RsA) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (R : F → 𝒜) (s₀ : F) (B : 𝒜),
        (∀ s t, R s - R t = ι (t - s) * (R s * R t)) →
        (∀ s, R s₀ * R s = R s * R s₀) →
        R s₀ * B = 1 → B * R s₀ = 1 →
        ∀ s, isResolvent ι s (ι s₀ - B) (R s)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜),
      (∀ c x, ι c * x = x * ι c) →
      (∀ s t, R s - R t = ι (t - s) * (R s * R t)) →
      (∀ s t, R s * R t = R t * R s) →
      (∀ s t : F, ∀ x : 𝒜, R s * x = 0 ↔ R t * x = 0) ∧
      (∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) ↔ (∃ x : 𝒜, R t * x = y))) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      ι 1 = 1 →
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ a b, ι (a * b) = ι a * ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s lam mu : F) (A Rs v g : 𝒜),
        isResolvent ι s A Rs →
        (A * v = ι lam * v → s ≠ lam → Rs * v = ι (s - lam)⁻¹ * v) ∧
        (Rs * v = ι mu * v → mu ≠ 0 → A * v = ι (s - mu⁻¹) * v) ∧
        (g * A = A * g → (∀ c, g * ι c = ι c * g) → g * Rs = Rs * g)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      ι 1 = 1 →
      (∀ a b, ι (a * b) = ι a * ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s : F) (A Rs : 𝒜) (n : ℕ),
        s ≠ 0 → isResolvent ι s A Rs →
        (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
        Rs = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (conj : F → F) (star : 𝒜 → 𝒜),
      (∀ a, ι (-a) = -ι a) →
      (∀ c x, ι c * x = x * ι c) →
      star 1 = 1 →
      (∀ x y, star (x * y) = star y * star x) →
      (∀ x y, star (x - y) = star x - star y) →
      (∀ x, star (-x) = -star x) →
      (∀ c, star (ι c) = ι (conj c)) →
      ∀ (i : F) (A Rm : 𝒜),
        conj i = -i → star A = A →
        isResolvent ι (-i) A Rm →
        cayleyTransform ι i A Rm * star (cayleyTransform ι i A Rm) = 1 ∧
        star (cayleyTransform ι i A Rm) * cayleyTransform ι i A Rm = 1)
    := by
  exact ⟨part1, part2, part3, part4, part5, part6, part7⟩

end OMA.MO185823

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  exact OMA.MO185823.main'
