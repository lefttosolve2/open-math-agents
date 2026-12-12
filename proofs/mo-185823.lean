import OMAStatements.S_mo_185823
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/- The induction invariant for the finite Neumann sum is
∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
  ι 1 = 1 →
  (∀ a b, ι (a * b) = ι a * ι b) →
  (∀ c x, ι c * x = x * ι c) →
  ∀ (s : F) (A : 𝒜) (n : ℕ), s ≠ 0 →
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
    neumannSum ι s A n * (ι s - A) = 1 - ι (s⁻¹ ^ n) * A ^ n.
-/

open OMA.S_mo_185823

private theorem neumann_telescope {F 𝒜 : Type} [Field F] [Ring 𝒜]
    (ι : F → 𝒜) (hone : ι 1 = 1) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (s : F) (A : 𝒜) (n : ℕ) (hs : s ≠ 0) :
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
    neumannSum ι s A n * (ι s - A) = 1 - ι (s⁻¹ ^ n) * A ^ n := by
  induction n with
  | zero => simp [neumannSum, hone]
  | succ n ih =>
    have hpower : ι s * ι (s⁻¹ ^ (n + 1)) = ι (s⁻¹ ^ n) := by
      rw [← hmul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    have hpowers : A * A ^ n = A ^ (n + 1) := (pow_succ' A n).symm
    have hleft : (ι s - A) * (ι (s⁻¹ ^ (n + 1)) * A ^ n) =
        ι (s⁻¹ ^ n) * A ^ n - ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1) := by
      rw [sub_mul, ← mul_assoc (ι s), hpower, ← mul_assoc A,
        ← hcentral (s⁻¹ ^ (n + 1)) A, mul_assoc, hpowers]
    have hright : (ι (s⁻¹ ^ (n + 1)) * A ^ n) * (ι s - A) =
        ι (s⁻¹ ^ n) * A ^ n - ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1) := by
      rw [mul_sub, mul_assoc, ← hcentral s (A ^ n), ← mul_assoc,
        ← hcentral s (ι (s⁻¹ ^ (n + 1))), hpower, mul_assoc, ← pow_succ]
    constructor
    · rw [neumannSum, mul_add, ih.1, hleft]
      abel
    · rw [neumannSum, add_mul, ih.2, hright]
      abel

private theorem commute_inverse_right {𝒜 : Type} [Ring 𝒜] {a b y : 𝒜}
    (hab : a * b = b * a) (hby : b * y = 1) (hyb : y * b = 1) :
    a * y = y * a := by
  calc
    a * y = (y * b) * (a * y) := by rw [hyb, one_mul]
    _ = y * ((b * a) * y) := by simp only [mul_assoc]
    _ = y * ((a * b) * y) := by rw [hab]
    _ = (y * a) * (b * y) := by simp only [mul_assoc]
    _ = y * a := by rw [hby, mul_one]

private theorem central_sub_commute {𝒜 : Type} [Ring 𝒜] {x y a : 𝒜}
    (hx : ∀ z, x * z = z * x) (hy : ∀ z, y * z = z * y) :
    (x - a) * (y - a) = (y - a) * (x - a) := by
  calc
    (x - a) * (y - a) = x * y - x * a - a * y + a * a := by noncomm_ring
    _ = y * x - a * x - y * a + a * a := by rw [hx y, hx a, hy a]
    _ = (y - a) * (x - a) := by noncomm_ring

private theorem inverse_sub {𝒜 : Type} [Ring 𝒜] {a b x y : 𝒜}
    (hxa : x * a = 1) (hby : b * y = 1) :
    x * (b - a) * y = x - y := by
  rw [mul_sub, sub_mul, hxa, mul_assoc x b, hby, mul_one, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hcentral s t A Rs Rt hs ht
    have hd : (ι t - A) - (ι s - A) = ι (t - s) := by
      rw [hsub]
      abel
    constructor
    · calc
        Rs - Rt = Rs * ((ι t - A) - (ι s - A)) * Rt := (inverse_sub hs.2 ht.1).symm
        _ = ι (t - s) * (Rs * Rt) := by
          rw [hd, ← hcentral (t - s) Rs, mul_assoc]
    · have h := central_sub_commute (a := A) (hcentral t) (hcentral s)
      exact commute_inverse_right (commute_inverse_right h hs.1 hs.2).symm ht.1 ht.2
  · intro F 𝒜 _ _ ι s A B RsA RsB hA hB
    have hd : (ι s - B) - (ι s - A) = A - B := by abel
    constructor
    · rw [← hd]
      exact (inverse_sub hA.2 hB.1).symm
    · rw [← hd]
      rw [mul_sub, sub_mul, hB.2, one_mul, mul_assoc RsB, hA.1, mul_one]
  · intro F 𝒜 _ _ ι hsub hcentral R s₀ B hR hcomm hright hleft s
    let P := R s
    let Q := R s₀
    let d := ι (s - s₀)
    have hdiff : Q - P = d * (Q * P) := hR s₀ s
    have hBP : B * P = 1 - d * P := by
      have h : B * (Q - P) = d * P := calc
        _ = B * (d * (Q * P)) := by rw [hdiff]
        _ = d * ((B * Q) * P) := by
          rw [← mul_assoc B d, ← hcentral (s - s₀) B]
          simp only [mul_assoc, d]
        _ = d * P := by rw [show B * Q = 1 from hleft, one_mul]
      rw [mul_sub, show B * Q = 1 from hleft] at h
      rw [← h]
      abel
    have hPB : P * B = 1 - d * P := by
      have h : (Q - P) * B = d * P := calc
        _ = (d * (Q * P)) * B := by rw [hdiff]
        _ = d * (P * (Q * B)) := by
          rw [show Q * P = P * Q from hcomm s]
          simp only [mul_assoc]
        _ = d * P := by rw [show Q * B = 1 from hright, mul_one]
      rw [sub_mul, show Q * B = 1 from hright] at h
      rw [← h]
      abel
    have hshift : ι s - (ι s₀ - B) = d + B := by
      dsimp only [d]
      rw [hsub]
      abel
    change (ι s - (ι s₀ - B)) * P = 1 ∧ P * (ι s - (ι s₀ - B)) = 1
    rw [hshift, add_mul, mul_add, hBP, hPB, ← hcentral (s - s₀) P]
    constructor <;> abel
  · intro F 𝒜 _ _ ι R hcentral hR hcomm
    have hfactorLeft (s t : F) : R s = (1 + ι (t - s) * R s) * R t := calc
      R s = R t + (R s - R t) := by abel
      _ = R t + ι (t - s) * (R s * R t) := by rw [hR s t]
      _ = _ := by rw [add_mul, one_mul, mul_assoc]
    have hfactorRight (s t : F) : R s = R t * (1 + ι (t - s) * R s) := calc
      R s = (1 + ι (t - s) * R s) * R t := hfactorLeft s t
      _ = _ := by
        rw [add_mul, one_mul, mul_assoc, hcomm s t, ← mul_assoc,
          hcentral (t - s) (R t), mul_assoc, mul_add, mul_one]
    have hkernel (s t : F) (x : 𝒜) (hx : R t * x = 0) : R s * x = 0 := by
      rw [hfactorLeft s t, mul_assoc, hx, mul_zero]
    have hrange (s t : F) (y : 𝒜) (hy : ∃ x : 𝒜, R s * x = y) :
        ∃ x : 𝒜, R t * x = y := by
      obtain ⟨x, rfl⟩ := hy
      refine ⟨(1 + ι (t - s) * R s) * x, ?_⟩
      rw [← mul_assoc, ← hfactorRight s t]
    exact ⟨fun s t x => ⟨hkernel t s x, hkernel s t x⟩,
      fun s t y => ⟨hrange s t y, hrange t s y⟩⟩
  · intro F 𝒜 _ _ ι hone hsub hmul hcentral s lam mu A Rs v g hRs
    have hinv (a : F) (ha : a ≠ 0) : ι a⁻¹ * ι a = 1 := by
      rw [← hmul, inv_mul_cancel₀ ha, hone]
    refine ⟨?_, ?_, ?_⟩
    · intro hv hne
      have hXv : (ι s - A) * v = ι (s - lam) * v := by
        rw [sub_mul, hv, hsub, sub_mul]
      calc
        Rs * v = Rs * ((ι (s - lam)⁻¹ * ι (s - lam)) * v) := by
          rw [hinv (s - lam) (sub_ne_zero.mpr hne), one_mul]
        _ = ι (s - lam)⁻¹ * (Rs * (ι (s - lam) * v)) := by
          simp only [← mul_assoc, hcentral (s - lam)⁻¹ Rs]
        _ = ι (s - lam)⁻¹ * v := by rw [← hXv, ← mul_assoc Rs, hRs.2, one_mul]
    · intro hv hne
      have h : ι mu * ((ι s - A) * v) = v := calc
        _ = (ι s - A) * (ι mu * v) := by
          simp only [← mul_assoc, hcentral mu (ι s - A)]
        _ = v := by rw [← hv, ← mul_assoc, hRs.1, one_mul]
      have hXv : (ι s - A) * v = ι mu⁻¹ * v := calc
        _ = (ι mu⁻¹ * ι mu) * ((ι s - A) * v) := by rw [hinv mu hne, one_mul]
        _ = _ := by rw [mul_assoc, h]
      rw [sub_mul] at hXv
      rw [hsub, sub_mul, ← hXv]
      abel
    · intro hg hgscalar
      apply commute_inverse_right (b := ι s - A) _ hRs.1 hRs.2
      rw [mul_sub, sub_mul, hgscalar s, hg]
  · intro F 𝒜 _ _ ι hone hmul hcentral s A Rs n hs hRs
    obtain ⟨hleft, hright⟩ := neumann_telescope ι hone hmul hcentral s A n hs
    refine ⟨hleft, ?_⟩
    have h : neumannSum ι s A n = Rs - ι (s⁻¹ ^ n) * (A ^ n * Rs) := calc
      _ = (neumannSum ι s A n * (ι s - A)) * Rs := by rw [mul_assoc, hRs.1, mul_one]
      _ = _ := by rw [hright, sub_mul, one_mul, mul_assoc]
    rw [h]
    abel
  · intro F 𝒜 _ _ ι conj star hneg hcentral hstarone hstarmul hstarsub hstarneg
      hstarscalar i A Rm hconji hstarA hRm
    let X := ι i - A
    let Y := ι (-i) - A
    change Y * Rm = 1 ∧ Rm * Y = 1 at hRm
    have hstarX : star X = Y := by
      dsimp only [X, Y]
      rw [hstarsub, hstarA, hstarscalar, hconji]
    have hstarY : star Y = X := by
      dsimp only [X, Y]
      rw [hstarsub, hstarA, hneg, hstarneg, hstarscalar, hconji, hneg, neg_neg]
    have hstarR_X : star Rm * X = 1 := by
      rw [← hstarY, ← hstarmul, hRm.1, hstarone]
    have hX_starR : X * star Rm = 1 := by
      rw [← hstarY, ← hstarmul, hRm.2, hstarone]
    have hXY : X * Y = Y * X := central_sub_commute (hcentral i) (hcentral (-i))
    have hXR : X * Rm = Rm * X := commute_inverse_right hXY hRm.1 hRm.2
    have hC : cayleyTransform ι i A Rm = X * Rm := by
      unfold cayleyTransform
      rw [show A - ι i = -X by dsimp only [X]; abel, neg_mul_neg]
    rw [hC, hstarmul, hstarX]
    constructor
    · calc
        _ = Rm * (X * star Rm) * Y := by rw [hXR]; simp only [mul_assoc]
        _ = 1 := by rw [hX_starR, mul_one, hRm.2]
    · calc
        _ = star Rm * (Y * X) * Rm := by simp only [mul_assoc]
        _ = (star Rm * X) * (Y * Rm) := by rw [← hXY]; simp only [mul_assoc]
        _ = 1 := by rw [hstarR_X, hRm.1, one_mul]
