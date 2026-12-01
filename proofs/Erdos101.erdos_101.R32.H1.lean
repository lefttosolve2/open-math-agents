import OMAReductions.R_Erdos101_erdos_101_R32
import Mathlib

/-!
# Erdős Problem 101 — R32.H1 proved

Intrinsic endpoint-interior split of every 4-point line of `S` with strict
open-segment betweenness and strict shifted-quadratic domination.
Companion of the reduction `R32` (which carries `H1 -> H2 -> statement`).

Proof content:
* strict Jensen for the coordinatewise squared norm via the certificate
  `(1-t) A + t B - sqn ((1-t) a + t b) = (1-t) t sqn (a-b)`;
* parameterize each 4-point line by `lineMap`, endpoints = min/max parameter,
  interiors = the two remaining points, strict by distinctness of parameters;
* reparameterization lemma `lineMap (lineMap a b u) (lineMap a b v) w =
  lineMap a b ((1-w) u + w v)` from `AffineMap.apply_lineMap`.
-/

namespace OMA.LeadR32H1

open EuclideanGeometry Finset AffineMap
open scoped Classical

/-- Target statement (verbatim from the reduction R32). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (Ends IntPts : AffineSubspace ℝ ℝ² → Finset ℝ²),
      ∀ L ∈ B,
        (Ends L).card = 2 ∧
        (IntPts L).card = 2 ∧
        Disjoint (Ends L) (IntPts L) ∧
        Ends L ∪ IntPts L = S.filter (fun p => p ∈ L) ∧
        ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ Ends L = {e₀, e₁} ∧
          (∀ q ∈ IntPts L, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
          (∀ (c : ℝ²) (q : ℝ²), q ∈ IntPts L →
            (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
              max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                  ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2))

/-! ## Strict quadratic convexity bricks -/

/-- Coordinatewise squared norm (avoids `WithLp` coercion friction). -/
def sqn (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

lemma sqn_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < sqn v := by
  simp only [sqn]
  by_contra h
  apply hv
  ext i
  have h0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  have h1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  fin_cases i <;> assumption

/-- Jensen certificate: the convexity defect is exactly `(1-t) t sqn (a-b)`. -/
lemma sqn_jensen_identity (a b : Fin 2 → ℝ) (t : ℝ) :
    (1 - t) * sqn a + t * sqn b - sqn ((1 - t) • a + t • b) = (1 - t) * t * sqn (a - b) := by
  have h0 : ((1 - t) • a + t • b) 0 = (1 - t) * a 0 + t * b 0 := by
    simp [Pi.add_apply, Pi.smul_apply]
  have h1 : ((1 - t) • a + t • b) 1 = (1 - t) * a 1 + t * b 1 := by
    simp [Pi.add_apply, Pi.smul_apply]
  have h0' : (a - b) 0 = a 0 - b 0 := by simp
  have h1' : (a - b) 1 = a 1 - b 1 := by simp
  simp only [sqn, h0, h1, h0', h1']
  ring

theorem sqn_strict_jensen {a b : Fin 2 → ℝ} (hab : a ≠ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sqn ((1 - t) • a + t • b) < (1 - t) * sqn a + t * sqn b := by
  have hpos : 0 < (1 - t) * t * sqn (a - b) :=
    mul_pos (mul_pos (by linarith) ht0) (sqn_pos (sub_ne_zero.mpr hab))
  linarith [sqn_jensen_identity a b t, hpos]

/-- Strict pinch: a strict interior point of `[e₀, e₁]` has strictly smaller
shifted squared norm than the farthest endpoint, for every center `c`. -/
theorem sqn_strict_pinch {e₀ e₁ q c : Fin 2 → ℝ} (hne : e₀ ≠ e₁)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : q = (1 - t) • e₀ + t • e₁) :
    sqn (q - c) < max (sqn (e₀ - c)) (sqn (e₁ - c)) := by
  have hq0 : q - c = (1 - t) • (e₀ - c) + t • (e₁ - c) := by
    rw [hq]; ext i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
  have hne' : e₀ - c ≠ e₁ - c := by
    intro he; exact hne (by ext i; simpa using congrFun he i)
  have hj := sqn_strict_jensen hne' ht0 ht1
  rw [← hq0] at hj
  have hmax : (1 - t) * sqn (e₀ - c) + t * sqn (e₁ - c) ≤
      max (sqn (e₀ - c)) (sqn (e₁ - c)) := by
    have h₁t : 0 ≤ 1 - t := by linarith
    cases' le_total (sqn (e₀ - c)) (sqn (e₁ - c)) with h h <;>
      simp only [max_eq_right h, max_eq_left h] <;>
      nlinarith
  exact hj.trans_le hmax

/-! ## Line parameterization -/

/-- Reparameterization along one `lineMap`. -/
theorem rep_lineMap (a b : ℝ²) (u v w : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) w =
      AffineMap.lineMap a b ((1 - w) * u + w * v) := by
  have hf : (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] ℝ²) (AffineMap.lineMap (k := ℝ) u v w) =
      AffineMap.lineMap (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) w :=
    AffineMap.apply_lineMap _ u v w
  rw [← hf, AffineMap.lineMap_apply_ring]

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

/-- Each line of `linesWithPointsFor` is spanned by two distinct points of `S`. -/
lemma exists_pair_span {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ a b : ℝ², a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ L = line[ℝ, a, b] := by
  obtain ⟨a, haS, b, hbS, hne, rfl⟩ := hL.1
  exact ⟨a, b, haS, hbS, hne, rfl⟩

/-! ## The split -/

/-- Intrinsic `(2,2)` endpoint/interior split of one 4-point line, with strict
open-segment membership and strict shifted-quadratic domination of interiors. -/
theorem exists_split {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ p : Finset ℝ² × Finset ℝ²,
      p.1.card = 2 ∧
      p.2.card = 2 ∧
      Disjoint p.1 p.2 ∧
      p.1 ∪ p.2 = S.filter (fun q => q ∈ L) ∧
      ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ p.1 = {e₀, e₁} ∧
        (∀ q ∈ p.2, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
        (∀ (c q : ℝ²), q ∈ p.2 →
          (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
            max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2)) := by
  obtain ⟨a, b, haS, hbS, hab, hLeq⟩ := exists_pair_span hL
  let F := S.filter (fun p => p ∈ L)
  have hF4 : F.card = 4 := four_points hL
  -- parameter of each point of F along lineMap a b
  let tmap : ℝ² → ℝ := fun p =>
    if h : ∃ t : ℝ, AffineMap.lineMap a b t = p then Classical.choose h else 0
  have tmap_eq : ∀ p ∈ F, AffineMap.lineMap a b (tmap p) = p := by
    intro p hp
    have hpL : p ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hp).2
    have hmem : p ∈ line[ℝ, a, b] := hLeq ▸ hpL
    have hex : ∃ t : ℝ, AffineMap.lineMap a b t = p :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have hc : tmap p = Classical.choose hex := by
      show (if h : ∃ t : ℝ, AffineMap.lineMap a b t = p then Classical.choose h else 0) = _
      rw [dif_pos hex]
    rw [hc, Classical.choose_spec hex]
  let T := F.image tmap
  have hinj : Set.InjOn tmap (F : Set ℝ²) := by
    intro p hp q hq ht
    have := congrArg (fun t => AffineMap.lineMap a b t) ht
    rwa [tmap_eq p hp, tmap_eq q hq] at this
  have hT4 : T.card = 4 := by
    show (F.image tmap).card = 4
    rw [Finset.card_image_of_injOn hinj, hF4]
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT4]; decide)
  let te₀ := T.min' hTne
  let te₁ := T.max' hTne
  have hte₀' : te₀ = T.min' hTne := rfl
  have hte₁' : te₁ = T.max' hTne := rfl
  have htemin : ∀ x ∈ T, te₀ ≤ x := fun x hx => Finset.min'_le T x hx
  have htemax : ∀ x ∈ T, x ≤ te₁ := fun x hx => Finset.le_max' T x hx
  have hte_ne : te₀ ≠ te₁ := by
    intro hcon
    have hsub : T ⊆ {te₀} := by
      intro x hx
      rw [Finset.mem_singleton, hcon]
      exact le_antisymm (htemax x hx) (hcon ▸ htemin x hx)
    have h1 : T.card ≤ ({te₀} : Finset ℝ).card := Finset.card_le_card hsub
    have h2 : ({te₀} : Finset ℝ).card = 1 := Finset.card_singleton _
    omega
  obtain ⟨e₀, he₀F, hte₀⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
  obtain ⟨e₁, he₁F, hte₁⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
  have hte₀e : te₀ = tmap e₀ := hte₀'.trans hte₀.symm
  have hte₁e : te₁ = tmap e₁ := hte₁'.trans hte₁.symm
  have hne : e₀ ≠ e₁ := by
    intro h
    refine hte_ne ?_
    rw [hte₀e, hte₁e, h]
  have he₀map : AffineMap.lineMap a b te₀ = e₀ := by
    rw [hte₀e]; exact tmap_eq e₀ he₀F
  have he₁map : AffineMap.lineMap a b te₁ = e₁ := by
    rw [hte₁e]; exact tmap_eq e₁ he₁F
  -- strict data for an interior point, shared by the last two goals
  have hint : ∀ q ∈ F.erase e₀ |>.erase e₁,
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q ∧
        ∀ (c : ℝ²),
          (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
            max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2) := by
    intro q hq
    obtain ⟨hnp1, hmem'⟩ := Finset.mem_erase.mp hq
    obtain ⟨hnp0, hqF⟩ := Finset.mem_erase.mp hmem'
    have htq : tmap q ∈ T := Finset.mem_image.mpr ⟨q, hqF, rfl⟩
    have hteq0 : tmap q = te₀ → q = e₀ := fun h => calc
      q = AffineMap.lineMap a b (tmap q) := (tmap_eq q hqF).symm
      _ = AffineMap.lineMap a b te₀ := congrArg (AffineMap.lineMap a b) h
      _ = AffineMap.lineMap a b (tmap e₀) := congrArg (AffineMap.lineMap a b) hte₀.symm
      _ = e₀ := tmap_eq e₀ he₀F
    have hteq1 : tmap q = te₁ → q = e₁ := fun h => calc
      q = AffineMap.lineMap a b (tmap q) := (tmap_eq q hqF).symm
      _ = AffineMap.lineMap a b te₁ := congrArg (AffineMap.lineMap a b) h
      _ = AffineMap.lineMap a b (tmap e₁) := congrArg (AffineMap.lineMap a b) hte₁.symm
      _ = e₁ := tmap_eq e₁ he₁F
    have hlt0 : te₀ < tmap q := lt_of_le_of_ne (htemin _ htq) fun h => hnp0 (hteq0 h.symm)
    have hlt1 : tmap q < te₁ := lt_of_le_of_ne (htemax _ htq) fun h => hnp1 (hteq1 h)
    have hte₀1 : te₀ < te₁ := lt_trans hlt0 hlt1
    have hden : te₁ - te₀ ≠ 0 := sub_ne_zero.mpr hte₀1.ne'
    set s : ℝ := (tmap q - te₀) / (te₁ - te₀) with hsdef
    have hs0 : 0 < s := div_pos (sub_pos.mpr hlt0) (sub_pos.mpr hte₀1)
    have hmult : tmap q - te₀ = s * (te₁ - te₀) := by
      rw [hsdef]; field_simp
    have hs1 : s < 1 := by
      rw [hsdef, div_lt_one (sub_pos.mpr hte₀1)]
      linarith
    have hlin : (1 - s) * te₀ + s * te₁ = tmap q := by linarith
    have hrep : AffineMap.lineMap e₀ e₁ s = q := by
      rw [← he₀map, ← he₁map, rep_lineMap, hlin, tmap_eq q hqF]
    have hnef : (e₀ : Fin 2 → ℝ) ≠ (e₁ : Fin 2 → ℝ) := by
      intro hf; refine hne ?_; ext i; exact congrFun hf i
    refine ⟨s, hs0, hs1, hrep, fun c => ?_⟩
    have heqmod : (q : Fin 2 → ℝ) = (1 - s) • (e₀ : Fin 2 → ℝ) + s • (e₁ : Fin 2 → ℝ) := by
      rw [← hrep]
      ext i
      show (s • (e₁ -ᵥ e₀) +ᵥ e₀).ofLp i = (1 - s) • (e₀ : Fin 2 → ℝ) i + s • (e₁ : Fin 2 → ℝ) i
      have h1 : ((s • (e₁ -ᵥ e₀) +ᵥ e₀ : ℝ²) : Fin 2 → ℝ) =
          (s • (e₁ -ᵥ e₀) : Fin 2 → ℝ) + (e₀ : Fin 2 → ℝ) := rfl
      have h2 : (s • (e₁ -ᵥ e₀) : Fin 2 → ℝ) = s • ((e₁ -ᵥ e₀) : Fin 2 → ℝ) := rfl
      have h3 : ((e₁ -ᵥ e₀) : Fin 2 → ℝ) = (e₁ : Fin 2 → ℝ) - (e₀ : Fin 2 → ℝ) := rfl
      rw [h1, h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      ring
    have hpinch := sqn_strict_pinch hnef hs0 hs1 heqmod (c := (c : Fin 2 → ℝ))
    simpa only [sqn, Pi.sub_apply] using hpinch
  refine' ⟨({e₀, e₁}, F.erase e₀ |>.erase e₁), by simp [hne], ?_, ?_, ?_,
    e₀, e₁, hne, rfl, ?_, ?_⟩
  · suffices h : (F.erase e₀ |>.erase e₁).card = 2 by simpa using h
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, he₁F⟩),
      Finset.card_erase_of_mem he₀F]
    omega
  · suffices h : Disjoint ({e₀, e₁} : Finset ℝ²) (F.erase e₀ |>.erase e₁) by simpa using h
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at h1 h2
    rcases h2 with ⟨hnp1, hnp0, _⟩
    rcases h1 with rfl | rfl
    · exact absurd rfl hnp0
    · exact absurd rfl hnp1
  · suffices h : ({e₀, e₁} : Finset ℝ²) ∪ (F.erase e₀ |>.erase e₁) = F by simpa using h
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      not_or]
    constructor
    · rintro ((rfl | rfl) | ⟨_, _, hpF⟩)
      · exact he₀F
      · exact he₁F
      · exact hpF
    · intro hp
      by_cases h0 : p = e₀
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : p = e₁
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨h1, h0, hp⟩
  · intro q hq
    obtain ⟨t, ht0, ht1, hrep, _⟩ := hint q hq
    exact ⟨t, ht0, ht1, hrep⟩
  · intro c q hq
    obtain ⟨_, _, _, _, hdom⟩ := hint q hq
    exact hdom c

/-! ## H1 -/

theorem h1 : H1 := by
  intro S B hB
  classical
  have hex' : ∀ L : AffineSubspace ℝ ℝ², ∃ p : Finset ℝ² × Finset ℝ²,
      L ∈ B → p.1.card = 2 ∧ p.2.card = 2 ∧ Disjoint p.1 p.2 ∧
        p.1 ∪ p.2 = S.filter (fun q => q ∈ L) ∧
        ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ p.1 = {e₀, e₁} ∧
          (∀ q ∈ p.2, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
          (∀ (c q : ℝ²), q ∈ p.2 →
            (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
              max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                  ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2)) := by
    intro L
    by_cases hLB : L ∈ B
    · obtain ⟨p, hp⟩ := exists_split (hB L hLB)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(∅, ∅), fun h => absurd h hLB⟩
  choose! sel hsel using hex'
  exact ⟨(fun L => (sel L).1), (fun L => (sel L).2), fun L hLB => hsel L hLB⟩

end OMA.LeadR32H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R32.H1 := OMA.LeadR32H1.h1
