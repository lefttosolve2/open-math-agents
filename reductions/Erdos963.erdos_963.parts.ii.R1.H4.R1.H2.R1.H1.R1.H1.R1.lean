import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1

/-! A finite interval suffices for the eight-element problem. Compress a counterexample by
simultaneously approximating seven generators and preserving all eight-term relations. -/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Finset

/-- The dimension-six residue-class bound proved in the sibling branch. -/
def H1 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 32

/-- Finite search on seven generators in one residue class modulo eight. Each candidate
point is a difference of two disjoint subset sums of the generators. -/
def H2 : Prop :=
  ∀ (B W : Finset ℤ) (r : ℤ), (r = 1 ∨ r = 5) → B ⊆ W → B.card = 7 →
    (∀ b ∈ B, b % 8 = r ∧ b.natAbs ≤ 8 * 64 ^ 6) → AddDissociated (B : Set ℤ) → W.card = 65 →
    (∀ w ∈ W, w % 4 = 1 ∧
      ∃ U ⊆ B, ∃ V ⊆ B, Disjoint U V ∧ w = U.sum id - V.sum id) →
    ∃ D ⊆ W, D.card = 8 ∧ AddDissociated (D : Set ℤ)

lemma generators {W : Finset ℤ} (prev : H1) (hc : W.card = 65)
    (hm : ∀ w ∈ W, w % 4 = 1) :
    ∃ (B : Finset ℤ) (r : ℤ), (r = 1 ∨ r = 5) ∧ B ⊆ W ∧ B.card = 7 ∧
      (∀ b ∈ B, b % 8 = r) ∧ AddDissociated (B : Set ℤ) := by
  let A := W.filter (fun w => w % 8 = 1)
  let C := W.filter (fun w => ¬ w % 8 = 1)
  have hs : A.card + C.card = W.card := card_filter_add_card_filter_not _
  obtain ⟨F, r, hr, hFW, hF, hFr⟩ : ∃ (F : Finset ℤ) (r : ℤ),
      (r = 1 ∨ r = 5) ∧ F ⊆ W ∧ 33 ≤ F.card ∧ ∀ x ∈ F, x % 8 = r := by
    by_cases h : 33 ≤ A.card
    · exact ⟨A, 1, Or.inl rfl, filter_subset _ _, h, fun x hx => (mem_filter.mp hx).2⟩
    · refine ⟨C, 5, Or.inr rfl, filter_subset _ _, by omega, ?_⟩
      intro x hx
      obtain ⟨hxW, hx1⟩ := mem_filter.mp hx
      have := hm x hxW
      omega
  by_contra! hn
  have h := prev F (fun x hx => hm x (hFW hx)) (by
    intro B hBF hBc
    exact hn B r hr (hBF.trans hFW) hBc (fun b hb => hFr b (hBF hb)))
  omega

lemma signed_cover {B W : Finset ℤ} (hBW : B ⊆ W) (hc : B.card = 7)
    (hB : AddDissociated (B : Set ℤ))
    (hn : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) (w : ℤ) (hw : w ∈ W) :
    ∃ U ⊆ B, ∃ V ⊆ B, Disjoint U V ∧ w = U.sum id - V.sum id := by
  by_cases h : w ∈ B
  · exact ⟨{w}, singleton_subset_iff.mpr h, ∅, empty_subset _, by simp, by simp⟩
  obtain ⟨S, T, hS, hT, hd, hne, he⟩ := not_addDissociated_iff_exists_disjoint.mp
    (hn (insert w B) (insert_subset hw hBW) (by rw [card_insert_of_notMem h, hc]))
  have hS' : S ⊆ insert w B := coe_subset.mp hS
  have hT' : T ⊆ insert w B := coe_subset.mp hT
  by_cases hs : w ∈ S
  · have ht := (disjoint_left.mp hd hs)
    refine ⟨T, (subset_insert_iff_of_notMem ht).mp hT', S.erase w,
      (subset_insert_iff.mp hS'), hd.symm.mono_right (erase_subset _ _), ?_⟩
    change w = (∑ x ∈ T, x) - ∑ x ∈ S.erase w, x
    have := add_sum_erase S (fun x : ℤ => x) hs
    change (∑ x ∈ S, x) = ∑ x ∈ T, x at he
    omega
  · have hsB := (subset_insert_iff_of_notMem hs).mp hS'
    by_cases ht : w ∈ T
    · refine ⟨S, hsB, T.erase w, subset_insert_iff.mp hT',
        hd.mono_right (erase_subset _ _), ?_⟩
      change w = (∑ x ∈ S, x) - ∑ x ∈ T.erase w, x
      have := add_sum_erase T (fun x : ℤ => x) ht
      change (∑ x ∈ S, x) = ∑ x ∈ T, x at he
      omega
    · exact False.elim (hne (hB (coe_subset.mpr hsB)
        (coe_subset.mpr ((subset_insert_iff_of_notMem ht).mp hT')) he))

/-- Pigeonhole the fractional parts of the first multiples of each coordinate in
64 bins for each of the six unfixed generators. -/
lemma simultaneous (B : Finset ℤ) (hc : B.card = 6) (f : ℤ → ℚ) :
    ∃ (t : ℕ) (q : ℤ → ℤ), 1 ≤ t ∧ t ≤ 64 ^ 6 ∧
      ∀ x ∈ B, |64 * ((t : ℚ) * f x - (q x : ℚ))| ≤ 1 := by
  classical
  let value (k : Fin (64 ^ 6 + 1)) (x : ℤ) : ℚ := (k.val : ℚ) * f x
  let bin (k : Fin (64 ^ 6 + 1)) (x : B) : ↥(Ico (0 : ℤ) 64) :=
    ⟨⌊64 * Int.fract (value k x)⌋, mem_Ico.mpr ⟨Int.floor_nonneg.mpr (by positivity),
      Int.floor_lt.mpr (by
        change 64 * Int.fract (value k x) < (64 : ℚ)
        linarith [Int.fract_lt_one (value k x)])⟩⟩
  have pick (j k : Fin (64 ^ 6 + 1)) (hlt : j < k) (he : bin j = bin k) :
      ∃ (t : ℕ) (q : ℤ → ℤ), 1 ≤ t ∧ t ≤ 64 ^ 6 ∧
        ∀ x ∈ B, |64 * ((t : ℚ) * f x - (q x : ℚ))| ≤ 1 := by
    have hjk : j.val < k.val := hlt
    refine ⟨k.val - j.val, fun x => ⌊value k x⌋ - ⌊value j x⌋, by omega,
      by have := k.isLt; omega, ?_⟩
    intro x hx
    have eqFloor := congrArg Subtype.val (congrFun he ⟨x, hx⟩)
    change ⌊64 * Int.fract (value j x)⌋ = ⌊64 * Int.fract (value k x)⌋ at eqFloor
    have loJ := Int.floor_le (64 * Int.fract (value j x))
    have hiJ := Int.lt_floor_add_one (64 * Int.fract (value j x))
    have loK := Int.floor_le (64 * Int.fract (value k x))
    have hiK := Int.lt_floor_add_one (64 * Int.fract (value k x))
    rw [eqFloor] at loJ hiJ
    rw [Nat.cast_sub (Nat.le_of_lt hjk), Int.cast_sub]
    change |64 * (((k.val : ℚ) - j.val) * f x - (↑⌊value k x⌋ - ↑⌊value j x⌋))| ≤ 1
    rw [sub_mul]
    change |64 * ((value k x - value j x) - (↑⌊value k x⌋ - ↑⌊value j x⌋))| ≤ 1
    rw [abs_le]
    simp only [Int.fract] at loJ hiJ loK hiK
    constructor <;> linarith
  obtain ⟨j, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simp [Fintype.card_pi, Int.card_Ico, hc])
  rcases lt_or_gt_of_ne hne with h | h
  · exact pick j k h he
  · exact pick k j h he.symm

lemma sum_error (a K : ℚ) (q : ℤ → ℤ) (S : Finset ℤ)
    (he : ∀ x ∈ S, |64 * (a * x - q x)| ≤ K) :
    |64 * (a * (S.sum id : ℤ) - (S.sum q : ℤ))| ≤ S.card * K := by
  calc
    _ = |∑ x ∈ S, 64 * (a * x - q x)| := by
      congr 1
      simp only [Int.cast_sum, id_eq, mul_sub, sum_sub_distrib, ← mul_sum]
    _ ≤ ∑ x ∈ S, |64 * (a * x - q x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, K := sum_le_sum he
    _ = _ := by simp

/-- Disjointness keeps the error for a signed sum to at most seven bin widths. -/
lemma extend_approximation {B W : Finset ℤ} (hc : B.card = 7) (a : ℚ) (q : ℤ → ℤ)
    (hq : ∀ x ∈ B, |64 * (a * x - q x)| ≤ 1)
    (hr : ∀ w ∈ W, ∃ U ⊆ B, ∃ V ⊆ B, Disjoint U V ∧ w = U.sum id - V.sum id) :
    ∃ v : ℤ → ℤ, ∀ w ∈ W, |64 * (a * w - v w)| ≤ 7 := by
  classical
  have exists_round (w : ℤ) (hw : w ∈ W) : ∃ z : ℤ, |64 * (a * w - z)| ≤ 7 := by
    obtain ⟨U, hU, V, hV, hd, rfl⟩ := hr w hw
    refine ⟨U.sum q - V.sum q, ?_⟩
    have cuv : U.card + V.card ≤ 7 := by
      rw [← hc, ← card_union_of_disjoint hd]
      exact card_le_card (union_subset hU hV)
    have bound : (U.card : ℚ) + V.card ≤ 7 := by exact_mod_cast cuv
    have eu := (abs_le.mp (sum_error a 1 q U (fun x hx => hq x (hU hx))))
    have ev := (abs_le.mp (sum_error a 1 q V (fun x hx => hq x (hV hx))))
    rw [Int.cast_sub, Int.cast_sub, abs_le]
    constructor <;> linarith
  exact ⟨fun w => if h : w ∈ W then (exists_round w h).choose else 0, fun w hw => by
    simpa only [dif_pos hw] using (exists_round w hw).choose_spec⟩

/-- Equal subset sums on eight points give equal rounded sums, since the error in
their difference is strictly less than one integer unit. -/
lemma rounded_relation {W E S T : Finset ℤ} (hEW : E ⊆ W) (hc : E.card = 8)
    (hS : S ⊆ E) (hT : T ⊆ E) (hd : Disjoint S T) (he : S.sum id = T.sum id) (a : ℚ) (v : ℤ → ℤ)
    (hv : ∀ w ∈ W, |64 * (a * w - v w)| ≤ 7) : S.sum v = T.sum v := by
  have cards : S.card + T.card ≤ 8 := by
    rw [← hc, ← card_union_of_disjoint hd]
    exact card_le_card (union_subset hS hT)
  have bound : (S.card : ℚ) + T.card ≤ 8 := by exact_mod_cast cards
  have es := abs_le.mp (sum_error a 7 v S (fun x hx => hv x (hEW (hS hx))))
  have et := abs_le.mp (sum_error a 7 v T (fun x hx => hv x (hEW (hT hx))))
  rw [he] at es
  have lt₁ : ((S.sum v : ℤ) : ℚ) < ((T.sum v : ℤ) : ℚ) + 1 := by linarith
  have lt₂ : ((T.sum v : ℤ) : ℚ) < ((S.sum v : ℤ) : ℚ) + 1 := by linarith
  have z₁ : S.sum v < T.sum v + 1 := by exact_mod_cast lt₁
  have z₂ : T.sum v < S.sum v + 1 := by exact_mod_cast lt₂
  omega

lemma image_relations {W : Finset ℤ} (a : ℚ) (v : ℤ → ℤ)
    (hv : ∀ w ∈ W, |64 * (a * w - v w)| ≤ 7)
    (hi : Set.InjOn (fun w => w - 4 * v w) W)
    (hn : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) :
    ∀ D ⊆ W.image (fun w => w - 4 * v w), D.card = 8 → ¬ AddDissociated (D : Set ℤ) := by
  let g (w : ℤ) := w - 4 * v w
  intro D hD hDc hDd
  obtain ⟨E, hEW, rfl⟩ := OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.pas_sub_image hD
  have hiE : Set.InjOn g E := hi.mono (coe_subset.mpr hEW)
  have hc : E.card = 8 := (card_image_of_injOn hiE).symm.trans hDc
  obtain ⟨S, T, hS, hT, hd, hne, he⟩ := not_addDissociated_iff_exists_disjoint.mp (hn E hEW hc)
  have hSE : S ⊆ E := coe_subset.mp hS
  have hTE : T ⊆ E := coe_subset.mp hT
  change S.sum id = T.sum id at he
  have hr := rounded_relation hEW hc hSE hTE hd he a v hv
  have sum_image_g (U : Finset ℤ) (hU : U ⊆ E) :
      (U.image g).sum id = U.sum id - 4 * U.sum v := by
    rw [sum_image (hiE.mono (coe_subset.mpr hU))]
    simp only [g, id_eq, sum_sub_distrib, mul_sum]
  have eqIm : S.image g = T.image g := hDd
    (coe_subset.mpr (image_subset_image hSE)) (coe_subset.mpr (image_subset_image hTE)) (by
      change (S.image g).sum id = (T.image g).sum id
      rw [sum_image_g S hSE, sum_image_g T hTE, hr, he])
  exact hne ((image_eq_image_iff_of_injOn hiE hSE hTE).mp eqIm)

/-- Fix one generator as the denominator. Its normalized coordinate is exactly one
or minus one, so only the other six require simultaneous approximation. -/
lemma shrink {B W : Finset ℤ} {b : ℤ} {M : ℕ} (hb : b ∈ B) (hc : B.card = 7)
    (hL : 8 * 64 ^ 6 < b.natAbs) (hbW : b ∈ W) (hWc : W.card = 65)
    (hm : ∀ w ∈ W, w % 4 = 1) (hM : ∀ w ∈ W, w.natAbs ≤ M)
    (hr : ∀ w ∈ W, ∃ U ⊆ B, ∃ V ⊆ B, Disjoint U V ∧ w = U.sum id - V.sum id)
    (hn : ∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) :
    ∃ W' : Finset ℤ, W'.card = 65 ∧ (∀ w ∈ W', w % 4 = 1) ∧
      (∀ w ∈ W', w.natAbs < M) ∧
      ∀ D ⊆ W', D.card = 8 → ¬ AddDissociated (D : Set ℤ) := by
  let L : ℚ := b.natAbs
  have hpos : 0 < L := by
    change (0 : ℚ) < (b.natAbs : ℚ)
    exact_mod_cast (show 0 < b.natAbs by omega)
  have hLM : L ≤ M := by dsimp only [L]; exact_mod_cast hM b hbW
  obtain ⟨t, q, ht, htCap, hq⟩ := simultaneous (B.erase b) (by rw [card_erase_of_mem hb, hc])
    (fun x => (x : ℚ) / L)
  let a : ℚ := t / L
  have htL : 8 * (t : ℚ) < L := by
    change 8 * (t : ℚ) < (b.natAbs : ℚ)
    exact_mod_cast (show 8 * t < b.natAbs by omega)
  have ht₁ : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have haL : a * L = t := div_mul_cancel₀ _ hpos.ne'
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hsmall : a ≤ 1 / 8 := (div_le_iff₀ hpos).mpr (by linarith)
  have slope : 0 ≤ 1 - 4 * a := by linarith
  let q' (x : ℤ) := if x = b then (if 0 ≤ b then (t : ℤ) else -(t : ℤ)) else q x
  have err (x : ℤ) (hx : x ∈ B) : |64 * (a * x - q' x)| ≤ 1 := by
    by_cases he : x = b
    · subst x
      have absB : L = |(b : ℚ)| := by
        calc
          (b.natAbs : ℚ) = ((b.natAbs : ℤ) : ℚ) := by simp
          _ = ((|b| : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs b)
          _ = |(b : ℚ)| := by simp
      by_cases hp : 0 ≤ b
      · have hp' : (0 : ℚ) ≤ b := by exact_mod_cast hp
        rw [abs_of_nonneg hp'] at absB
        simp only [q', if_pos rfl, if_pos hp, Int.cast_natCast]
        rw [← absB, haL]
        norm_num
      · have hp' : (b : ℚ) < 0 := by exact_mod_cast (lt_of_not_ge hp)
        rw [abs_of_neg hp'] at absB
        simp only [q', if_pos rfl, if_neg hp, Int.cast_neg, Int.cast_natCast]
        rw [show (b : ℚ) = -L by linarith, mul_neg, haL]
        norm_num
    · simpa only [q', if_neg he, a, div_mul_eq_mul_div, mul_div_assoc] using
        hq x (mem_erase.mpr ⟨he, hx⟩)
  obtain ⟨v, hv⟩ := extend_approximation hc a q' err hr
  let g (w : ℤ) := w - 4 * v w
  have strict (x y : ℤ) (hx : x ∈ W) (hy : y ∈ W) (hlt : x < y) : g x < g y := by
    have hx4 := hm x hx
    have hy4 := hm y hy
    have gap : (x : ℚ) + 4 ≤ y := by exact_mod_cast (show x + 4 ≤ y by omega)
    have sep := mul_nonneg slope (sub_nonneg.mpr gap)
    have ex := abs_le.mp (hv x hx)
    have ey := abs_le.mp (hv y hy)
    have h : (x : ℚ) - 4 * (v x : ℚ) < (y : ℚ) - 4 * (v y : ℚ) := by
      nlinarith only [sep, hsmall, ex.2, ey.1]
    exact_mod_cast h
  have hi : Set.InjOn g W := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((strict x y hx hy h).ne he)
    · exact h
    · exact False.elim ((strict y x hy hx h).ne he.symm)
  refine ⟨W.image g, (card_image_of_injOn hi).trans hWc, ?_, ?_, image_relations a v hv hi hn⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    change (w - 4 * v w) % 4 = 1
    have := hm w hw
    omega
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hbnd : |(w : ℚ)| ≤ M := by
      have hz : |w| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hM w hw
      exact_mod_cast hz
    have e := abs_le.mp (hv w hw)
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp hbnd).1 slope
    have hi' := mul_le_mul_of_nonneg_left (abs_le.mp hbnd).2 slope
    have decrease : 1 ≤ a * (M : ℚ) := by
      calc
        (1 : ℚ) ≤ t := ht₁
        _ = a * L := haL.symm
        _ ≤ a * M := mul_le_mul_of_nonneg_left hLM ha
    have hz : |(w : ℚ) - 4 * (v w : ℚ)| < M := by
      rw [abs_lt]
      constructor <;> nlinarith only [e.1, e.2, lo, hi', decrease]
    have zlt : |g w| < (M : ℤ) := by exact_mod_cast hz
    rw [← Int.natCast_natAbs] at zlt
    exact_mod_cast zlt

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro prev bounded W hm hn
  by_contra! large
  obtain ⟨F, hFW, hFc⟩ := exists_subset_card_eq (show 65 ≤ W.card by omega)
  suffices descend : ∀ M : ℕ, ∀ X : Finset ℤ, X.card = 65 →
      (∀ x ∈ X, x % 4 = 1) → (∀ x ∈ X, x.natAbs ≤ M) →
      (∀ D ⊆ X, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → False by
    exact descend (F.sup Int.natAbs) F hFc (fun x hx => hm x (hFW hx))
      (fun _ hx => le_sup hx) (fun D hD => hn D (hD.trans hFW))
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro X hc hmod hM hno
    obtain ⟨B, r, hr, hBX, hBc, hBr, hBd⟩ := generators prev hc hmod
    have cover := signed_cover hBX hBc hBd hno
    by_cases small : ∀ b ∈ B, b.natAbs ≤ 8 * 64 ^ 6
    · obtain ⟨D, hDX, hDc, hDd⟩ := bounded B X r hr hBX hBc
        (fun b hb => ⟨hBr b hb, small b hb⟩) hBd hc (fun x hx => ⟨hmod x hx, cover x hx⟩)
      exact hno D hDX hDc hDd
    · push Not at small
      obtain ⟨b, hb, hlarge⟩ := small
      obtain ⟨Y, hYc, hYm, hYh, hYn⟩ :=
        shrink hb hBc hlarge (hBX hb) hc hmod hM cover hno
      have := hM b (hBX hb)
      exact ih (M - 1) (by omega) Y hYc hYm (fun y hy => by have := hYh y hy; omega) hYn

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1



