import OMAStatements.S_mo_338121
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A vertex-price certificate with box bounds, followed by an exact residual
search. The obstruction to a pure degree LP consists of two triangles
joined by three paths of length two. All other edges remain available.
-/
open OMA.S_mo_338121 Finset

namespace CoverPricing
variable {n : ℕ} {E F : Finset (Edge n)} {d : ℕ}

/-- Charge an edge once at each endpoint. -/
lemma charge {R : Type} [CommSemiring R] (hE : E ⊆ complete n)
    (p : Fin n → R) (x : Edge n → R) :
    (∑ v, p v * ∑ e ∈ row E v, x e) = ∑ e ∈ E, (p e.1 + p e.2) * x e := by
  simp only [row, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hne := ne_of_lt (mem_filter.mp (hE he)).2
  have splitEnds (v : Fin n) :
      (if v = e.1 ∨ v = e.2 then p v * x e else 0) =
      (if v = e.1 then p v * x e else 0) + (if v = e.2 then p v * x e else 0) := by
    by_cases h : v = e.1
    · subst v
      simp [hne]
    · simp [h]
  simp_rw [splitEnds]
  rw [sum_add_distrib]
  simp [add_mul]

lemma size_eq (hE : E ⊆ complete n) : entries E = 2 * E.card := by
  simpa [entries, Nat.mul_comm] using charge hE (fun _ => (1 : ℕ)) (fun _ => 1)

lemma links_eq (hE : E ⊆ complete n) (d D : ℕ) (reg : ∀ v, (row E v).card = D) :
    links E d = E.card + 2 * E.card * (D - d) := by
  rw [← size_eq hE]
  unfold links entries
  rw [sum_mul]
  simp only [card_product, card_range, reg]

/-- Binary selections also satisfy the box relaxation. -/
noncomputable def pick (F : Finset (Edge n)) (e : Edge n) : ℝ :=
  if e ∈ F then 1 else 0

lemma binary (hF : Factor E d F) : Relax E d (pick F) := by
  refine ⟨fun e _ => by unfold pick; split <;> simp, fun v => ?_⟩
  have h : (row E v).filter (fun e => e ∈ F) = row F v := by
    ext e
    simp only [row, mem_filter]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨hF.1 a.1, a.2⟩, a.1⟩⟩
  simp only [pick, sum_boole, h, hF.2]

lemma pickedCost (hs : F ⊆ E) (c : Edge n → ℝ) :
    value E c (pick F) = ∑ e ∈ F, c e := by
  have h : E.filter (fun e => e ∈ F) = F := by
    ext e
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun he => hs he
  unfold value pick
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, h]

lemma payment {x : Edge n → ℝ} (hE : E ⊆ complete n) (hx : Relax E d x)
    (p : Fin n → ℝ) :
    (∑ e ∈ E, (p e.1 + p e.2) * x e) = ∑ v, p v * d := by
  rw [← charge hE]
  simp only [hx.2]

lemma costGap {x : Edge n → ℝ} (hE : E ⊆ complete n) (hx : Relax E d x)
    (c : Edge n → ℝ) (p : Fin n → ℝ) :
    value E c x - lower E d c p =
      ∑ e ∈ E, (rc c p e * x e - min 0 (rc c p e)) := by
  unfold value lower
  rw [← payment hE hx p, ← sub_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [rc, sub_mul]

lemma penalty {r x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ r * x - min 0 r := by
  rcases le_total 0 r with hr | hr
  · rw [min_eq_left hr, sub_zero]
    exact mul_nonneg hr h.1
  · rw [min_eq_right hr]
    exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonpos_left h.2 hr)

lemma priceBound {x : Edge n → ℝ} (hE : E ⊆ complete n) (hx : Relax E d x)
    (c : Edge n → ℝ) (p : Fin n → ℝ) :
    lower E d c p ≤ value E c x := by
  rw [← sub_nonneg, costGap hE hx]
  exact sum_nonneg fun e he => penalty (hx.1 e he)

lemma oneEdge (hE : E ⊆ complete n) (hF : Factor E d F)
    (c : Edge n → ℝ) (p : Fin n → ℝ) {e : Edge n} (he : e ∈ E) :
    rc c p e * pick F e - min 0 (rc c p e) ≤ (∑ i ∈ F, c i) - lower E d c p := by
  rw [← pickedCost hF.1, costGap hE (binary hF)]
  exact single_le_sum (f := fun i => rc c p i * pick F i - min 0 (rc c p i))
    (fun i hi => penalty ((binary hF).1 i hi)) he

/-- Strict fixing preserves ties at the incumbent. -/
lemma keep (hE : E ⊆ complete n) (hF : Factor E d F)
    (c : Edge n → ℝ) (p : Fin n → ℝ) {U : ℝ} (hu : (∑ e ∈ F, c e) ≤ U) :
    F ∈ candidates E d c p U := by
  let g := U - lower E d c p
  have bound (e : Edge n) (he : e ∈ E) :
      rc c p e * pick F e - min 0 (rc c p e) ≤ g :=
    (oneEdge hE hF c p he).trans (sub_le_sub hu (le_refl _))
  refine mem_image.mpr ⟨F ∩ freeEdges E d c p U, mem_powerset.mpr inter_subset_right, ?_⟩
  ext e
  simp only [freeEdges, mem_union, mem_filter, mem_inter, abs_le]
  constructor
  · rintro (⟨he, hr⟩ | ⟨hf, _⟩)
    · by_contra hf
      have h := bound e he
      rw [pick, if_neg hf, mul_zero] at h
      change rc c p e < -g at hr
      linarith only [h, hr, min_le_right (0 : ℝ) (rc c p e)]
    · exact hf
  · intro hf
    have he := hF.1 hf
    rcases lt_or_ge (rc c p e) (-g) with h | h
    · exact Or.inl ⟨he, h⟩
    · refine Or.inr ⟨hf, he, h, ?_⟩
      have hr := bound e he
      rw [pick, if_pos hf, mul_one] at hr
      change rc c p e ≤ g
      linarith only [hr, min_le_left (0 : ℝ) (rc c p e)]

lemma solve (hE : E ⊆ complete n) (c : Edge n → ℝ) (p : Fin n → ℝ) (U : ℝ)
    (h : ∃ F, Factor E d F ∧ (∑ e ∈ F, c e) ≤ U) :
    ∃ F ∈ candidates E d c p U, Factor E d F ∧
      ∀ G, Factor E d G → (∑ e ∈ F, c e) ≤ ∑ e ∈ G, c e := by
  classical
  let pool := (candidates E d c p U).filter (Factor E d)
  obtain ⟨A, ha, hu⟩ := h
  have ha' : A ∈ pool := mem_filter.mpr ⟨keep hE ha c p hu, ha⟩
  obtain ⟨F, hf, best⟩ := pool.exists_min_image (fun S => ∑ e ∈ S, c e) ⟨A, ha'⟩
  refine ⟨F, (mem_filter.mp hf).1, (mem_filter.mp hf).2, fun G hg => ?_⟩
  rcases le_total (∑ e ∈ G, c e) U with hgu | hgu
  · exact best G (mem_filter.mpr ⟨keep hE hg c p hgu, hg⟩)
  · exact (best A ha').trans (hu.trans hgu)

/- An integrality gap with strictly positive weights. Each spoke costs
one, as does each triangle edge. Every remaining edge has premium B. -/
def cheap : Finset (Edge 9) :=
  {(0,1), (0,2), (1,2), (3,4), (3,5), (4,5),
   (0,6), (1,7), (2,8), (3,6), (4,7), (5,8)}

def cover : Finset (Edge 9) :=
  {(0,3), (1,2), (4,5), (0,6), (1,7), (2,8), (3,6), (4,7), (5,8)}

noncomputable def price (B : ℝ) (e : Edge 9) :=
  if e ∈ cheap then 1 else 1 + B

def twice (e : Edge 9) : ℕ :=
  if e ∈ cheap then (if e.2 < 6 then 1 else 2) else 0

noncomputable def halfPlan (e : Edge 9) : ℝ := (twice e : ℝ) * (1/2)

lemma total {x : Edge 9 → ℝ} (hx : Relax (complete 9) 2 x) :
    ∑ e ∈ complete 9, x e = 9 := by
  have h := payment (Finset.Subset.refl _) hx (fun _ => (1:ℝ))
  rw [← mul_sum] at h
  norm_num at h
  linarith

set_option maxHeartbeats 3000000 in
lemma halfFeasible : Relax (complete 9) 2 halfPlan := by
  constructor
  · intro e _
    unfold halfPlan twice
    split
    · split <;> norm_num
    · norm_num
  · have h : ∀ v : Fin 9, (∑ e ∈ row (complete 9) v, twice e) = 4 := by decide +kernel
    intro v
    unfold halfPlan
    rw [← sum_mul, ← Nat.cast_sum, h v]
    norm_num

lemma halfCost (B : ℝ) : value (complete 9) (price B) halfPlan = 9 := by
  refine Eq.trans (sum_congr rfl ?_) (total halfFeasible)
  intro e _
  by_cases h : e ∈ cheap
  · simp [price, h]
  · simp [price, halfPlan, twice, h]

lemma lpBest {B : ℝ} (hb : 0 < B) (x : Edge 9 → ℝ) (hx : Relax (complete 9) 2 x) :
    9 ≤ value (complete 9) (price B) x := by
  refine (total hx).symm.le.trans (sum_le_sum fun e he => ?_)
  have h : 1 ≤ price B e := by unfold price; split <;> linarith
  exact le_mul_of_one_le_left (hx.1 e he).1 h

/- The three middle vertices force both spokes each. The first triangle
would have to be a perfect matching, which violates parity. -/
set_option maxHeartbeats 3000000 in
lemma noCheap {F : Finset (Edge 9)} (hf : Factor (complete 9) 2 F) : ¬ F ⊆ cheap := by
  intro hs
  have deg (v : Fin 9) : (∑ e ∈ row cheap v, if e ∈ F then 1 else 0 : ℕ) = 2 := by
    have h : (row cheap v).filter (fun e => e ∈ F) = row F v := by
      ext e
      simp only [row, mem_filter]
      exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨hs a.1, a.2⟩, a.1⟩⟩
    rw [← card_filter, h, hf.2]
  have a := deg 0
  have b := deg 1
  have c := deg 2
  have u := deg 6
  have v := deg 7
  have w := deg 8
  rw [show row cheap 0 = {(0,1), (0,2), (0,6)} by decide] at a
  rw [show row cheap 1 = {(0,1), (1,2), (1,7)} by decide] at b
  rw [show row cheap 2 = {(0,2), (1,2), (2,8)} by decide] at c
  rw [show row cheap 6 = {(0,6), (3,6)} by decide] at u
  rw [show row cheap 7 = {(1,7), (4,7)} by decide] at v
  rw [show row cheap 8 = {(2,8), (5,8)} by decide] at w
  simp (disch := decide) only [sum_insert, sum_singleton] at a b c u v w
  have forced (i j : Edge 9)
      (h : (if i ∈ F then 1 else 0) + (if j ∈ F then 1 else 0) = 2) : i ∈ F := by
    by_contra hn
    rw [if_neg hn] at h
    split at h <;> omega
  rw [if_pos (forced _ _ u)] at a
  rw [if_pos (forced _ _ v)] at b
  rw [if_pos (forced _ _ w)] at c
  omega

set_option maxHeartbeats 3000000 in
lemma coverExact (B : ℝ) : Factor (complete 9) 2 cover ∧ ∑ e ∈ cover, price B e = 9 + B := by
  constructor
  · unfold Factor
    decide +kernel
  · unfold price
    rw [sum_ite, sum_const, sum_const,
      show (cover.filter (fun e => e ∈ cheap)).card = 8 by decide,
      show (cover.filter (fun e => e ∉ cheap)).card = 1 by decide]
    norm_num
    ring

lemma premium {B : ℝ} (hb : 0 < B) (F : Finset (Edge 9)) (hf : Factor (complete 9) 2 F) :
    9 + B ≤ ∑ e ∈ F, price B e := by
  obtain ⟨a, ha, hna⟩ := not_subset.mp (noCheap hf)
  have hc := total (binary hf)
  have hfcard : (F.card : ℝ) = 9 := by
    have h := pickedCost hf.1 (fun _ => (1:ℝ))
    simp [value, hc] at h
    linarith
  have h : B ≤ ∑ e ∈ F, (price B e - 1) := by
    have ha' : B = price B a - 1 := by simp [price, hna]
    refine ha'.le.trans ?_
    exact single_le_sum (f := fun e => price B e - 1)
      (fun i _ => by unfold price; split <;> linarith) ha
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hfcard] at h
  linarith

end CoverPricing

open CoverPricing

theorem OMA.solution : type_of% @OMA.S_mo_338121.main := by
  refine ⟨fun _ _ hE => ⟨size_eq hE, links_eq hE⟩, ?_, ?_⟩
  · intro B hb
    refine ⟨price B, ?_, ⟨halfPlan, halfFeasible, halfCost B⟩,
      lpBest hb, ⟨cover, coverExact B⟩, premium hb⟩
    intro e _
    unfold price
    split <;> linarith
  · intro n d E hE c y U
    refine ⟨fun _ hx => priceBound hE hx c y, ?_, fun _ hf => keep hE hf c y, solve hE c y U⟩
    unfold candidates
    exact card_image_le.trans (card_powerset _).le
