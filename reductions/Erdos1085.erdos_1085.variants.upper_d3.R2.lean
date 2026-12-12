import FormalConjectures.ErdosProblems.«1085»

/-
For each point choose d of its unit neighbors. Count simple three-step
paths from one root. Let L = log log n and t = floor(sqrt(L^3)).

* H1 counts paths with more than t alternatives on one of their two-step
  sections (the original two-step section counts as one possibility).
* H2 counts residual paths in endpoint fibers where no t points can meet
  every interior pair. For t ≥ 2 each path in such a fiber lies on a
  simple six-cycle, by avoiding its two interior points.

All other paths number at most 2nt². Indeed a hitting set of size t gives
at most t choices in one of two interior positions, then at most t choices
in the other. The bound on the minimum degree follows by comparing with
(d-2)^3. Vertex deletion gives the claimed bound for unordered unit edges.
-/

namespace OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R2

open Finset

section Counting

variable {X : Type*} [DecidableEq X]

/-- A minimum out-degree of d produces at least (d-2)^3 rooted
three-step paths even after forbidding returns to earlier vertices. -/
private lemma many_paths {S : Finset X} {N : X → Finset X} {d : ℕ}
    (hN : ∀ x ∈ S, N x ⊆ S ∧ (N x).card = d) {x : X} (hx : x ∈ S) :
    ∃ W : Finset (X × X × X), (d-2)^3 ≤ W.card ∧
      ∀ p ∈ W, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1 ∧
        p.2.1 ≠ x ∧ p.2.2 ≠ x ∧ p.2.2 ≠ p.1 := by
  let F : Finset (Σ _ : X, Σ _ : X, X) := (N x).sigma fun y =>
    ((N y).erase x).sigma fun z => N z \ {x,y}
  let g : (Σ _ : X, Σ _ : X, X) → X × X × X := fun p => (p.1,p.2.1,p.2.2)
  have hinj : Function.Injective g := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  refine ⟨F.image g, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simp only [F, card_sigma]
    have rows (y : X) (hy : y ∈ N x) :
        (d-2)*(d-2) ≤ ∑ z ∈ (N y).erase x, (N z \ {x,y}).card := by
      have hy' := (hN x hx).1 hy
      have hsize : d-2 ≤ ((N y).erase x).card := by
        have := pred_card_le_card_erase (s := N y) (a := x)
        rw [(hN y hy').2] at this
        omega
      calc
        _ ≤ ((N y).erase x).card * (d-2) := Nat.mul_le_mul_right _ hsize
        _ = ∑ _z ∈ (N y).erase x, (d-2) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun z hz => ?_
          have hz' := (hN y hy').1 (mem_erase.mp hz).2
          have hl := card_le_card_sdiff_add_card (s := N z) (t := {x,y})
          have hu : ({x,y} : Finset X).card ≤ 2 := by
            simpa using card_insert_le x ({y} : Finset X)
          rw [(hN z hz').2] at hl
          omega
    calc
      _ = (d-2)*((d-2)*(d-2)) := by ring
      _ ≤ (N x).card * ((d-2)*(d-2)) :=
        Nat.mul_le_mul_right _ (by rw [(hN x hx).2]; omega)
      _ = ∑ _y ∈ N x, ((d-2)*(d-2)) := by simp
      _ ≤ _ := sum_le_sum rows
  · intro p hp
    obtain ⟨⟨a,b,c⟩,h,rfl⟩ := mem_image.mp hp
    simp only [F, mem_sigma, mem_erase, mem_sdiff, mem_insert, mem_singleton, not_or] at h
    exact ⟨h.1,h.2.1.2,h.2.2.1,h.2.1.1,h.2.2.2⟩

/-- A transversal hits each interior pair in its first or second coordinate.
Once both two-step multiplicities are small, this costs at most 2t² paths. -/
private lemma thin_fiber {N : X → Finset X} {x w : X} {t : ℕ}
    (F : Finset (X × X × X))
    (ht : ∃ T : Finset X, T.card ≤ t ∧
      ∀ p ∈ F, p.1 ∈ T ∨ p.2.1 ∈ T)
    (hF : ∀ p ∈ F, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ w ∈ N p.2.1 ∧ p.2.2 = w ∧
      ((N x).filter (fun v => p.2.1 ∈ N v)).card ≤ t ∧
      ((N p.1).filter (fun v => w ∈ N v)).card ≤ t) :
    F.card ≤ 2*t^2 := by
  obtain ⟨T,hT,hit⟩ := ht
  let A := fun y => (N y).filter fun z => w ∈ N z
  let B := fun z => (N x).filter fun y => z ∈ N y
  let row := fun y => if (A y).card ≤ t then (A y).image (fun z => (y,z,w)) else ∅
  let col := fun z => if (B z).card ≤ t then (B z).image (fun y => (y,z,w)) else ∅
  have cover : F ⊆ T.biUnion row ∪ T.biUnion col := by
    rintro ⟨y,z,v⟩ h
    obtain ⟨hy,hz,hw,hvw,hB,hA⟩ := hF _ h
    change v = w at hvw
    subst v
    rcases hit _ h with hr|hc
    · apply mem_union.mpr ∘ Or.inl
      apply mem_biUnion.mpr
      refine ⟨y,hr,?_⟩
      change (A y).card ≤ t at hA
      unfold row
      rw [if_pos hA]
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hw⟩,rfl⟩
    · apply mem_union.mpr ∘ Or.inr
      apply mem_biUnion.mpr
      refine ⟨z,hc,?_⟩
      change (B z).card ≤ t at hB
      unfold col
      rw [if_pos hB]
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hz⟩,rfl⟩
  have small (f : X → Finset (X × X × X)) (hf : ∀ a, (f a).card ≤ t) :
      (T.biUnion f).card ≤ t^2 := by
    calc
      _ ≤ ∑ a ∈ T, (f a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ T, t := sum_le_sum fun a _ => hf a
      _ = T.card*t := by simp
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hT
  have hr : ∀ a, (row a).card ≤ t := by
    intro a
    unfold row
    split
    · exact card_image_le.trans ‹_›
    · simp
  have hc : ∀ a, (col a).card ≤ t := by
    intro a
    unfold col
    split
    · exact card_image_le.trans ‹_›
    · simp
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small row hr) (small col hc)))

/-- Partition the rooted paths. The first class has large two-step
multiplicity. In the second, no set of t points hits all pairs of internal
vertices joining the same endpoints, even among the remaining paths. -/
theorem path_split {S : Finset X} {N : X → Finset X} {d : ℕ}
    (hN : ∀ x ∈ S, N x ⊆ S ∧ (N x).card = d) {x : X} (hx : x ∈ S) (t : ℕ) :
    ∃ A B : Finset (X × X × X),
      (∀ p ∈ A, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1 ∧
        p.2.1 ≠ x ∧ p.2.2 ≠ x ∧ p.2.2 ≠ p.1 ∧
        (t < ((N x).filter (fun v => p.2.1 ∈ N v)).card ∨
         t < ((N p.1).filter (fun v => p.2.2 ∈ N v)).card)) ∧
      (∀ p ∈ B, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1 ∧
        p.2.1 ≠ x ∧ p.2.2 ≠ x ∧ p.2.2 ≠ p.1 ∧
        ((N x).filter (fun v => p.2.1 ∈ N v)).card ≤ t ∧
        ((N p.1).filter (fun v => p.2.2 ∈ N v)).card ≤ t ∧
        ∀ T : Finset X, T.card ≤ t →
          ∃ q ∈ B, q.2.2 = p.2.2 ∧ q.1 ∉ T ∧ q.2.1 ∉ T) ∧
      (d-2)^3 ≤ A.card + B.card + S.card*(2*t^2) := by
  classical
  obtain ⟨W,hw,paths⟩ := many_paths hN hx
  let heavy := fun p : X × X × X =>
    t < ((N x).filter (fun v => p.2.1 ∈ N v)).card ∨
    t < ((N p.1).filter (fun v => p.2.2 ∈ N v)).card
  let L := W.filter (fun p => ¬ heavy p)
  let hit := fun w => ∃ T : Finset X, T.card ≤ t ∧
    ∀ q ∈ L, q.2.2 = w → q.1 ∈ T ∨ q.2.1 ∈ T
  let R := L.filter (fun p => hit p.2.2)
  let B := L.filter (fun p => ¬ hit p.2.2)
  refine ⟨W.filter heavy, B, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hw',hh⟩ := mem_filter.mp hp
    obtain ⟨a,b,c,e,f,g⟩ := paths p hw'
    exact ⟨a,b,c,e,f,g,hh⟩
  · intro p hp
    obtain ⟨hl,hno⟩ := mem_filter.mp hp
    obtain ⟨hw',hsmall⟩ := mem_filter.mp hl
    obtain ⟨a,b,c,e,f,g⟩ := paths p hw'
    obtain ⟨h₁,h₂⟩ := not_or.mp hsmall
    refine ⟨a,b,c,e,f,g,le_of_not_gt h₁,le_of_not_gt h₂,?_⟩
    intro T hT
    by_contra! hn
    apply hno
    refine ⟨T,hT,?_⟩
    intro q hq hq'
    have hb : q ∈ B := mem_filter.mpr ⟨hq,by rw [hq']; exact hno⟩
    exact or_iff_not_imp_left.mpr (hn q hb hq')
  · have map : (R : Set (X × X × X)).MapsTo (fun p => p.2.2) S := by
      intro p hp
      obtain ⟨a,b,c,_⟩ := paths p (mem_filter.mp (mem_filter.mp hp).1).1
      exact (hN _ ((hN _ ((hN x hx).1 a)).1 b)).1 c
    have hR : R.card ≤ S.card*(2*t^2) := by
      rw [card_eq_sum_card_fiberwise map]
      have hf (w : X) (_ : w ∈ S) :
          (R.filter (fun p => p.2.2 = w)).card ≤ 2*t^2 := by
        by_cases h : hit w
        · apply thin_fiber (N := N) (x := x) (w := w)
          · obtain ⟨T,hT,ht⟩ := h
            exact ⟨T,hT,fun p hp => ht p (mem_filter.mp (mem_filter.mp hp).1).1
              (mem_filter.mp hp).2⟩
          · intro p hp
            obtain ⟨hr,hw'⟩ := mem_filter.mp hp
            obtain ⟨hw'',hs⟩ := mem_filter.mp (mem_filter.mp hr).1
            obtain ⟨a,b,c,_⟩ := paths p hw''
            obtain ⟨h₁,h₂⟩ := not_or.mp hs
            subst w
            exact ⟨a,b,c,rfl,le_of_not_gt h₁,le_of_not_gt h₂⟩
        · have he : R.filter (fun p => p.2.2 = w) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            obtain ⟨hr,hw'⟩ := mem_filter.mp hp
            exact h (hw' ▸ (mem_filter.mp hr).2)
          simp [he]
      exact (Finset.sum_le_sum hf).trans_eq (by simp)
    have h₁ : (W.filter heavy).card + L.card = W.card := card_filter_add_card_filter_not _
    have h₂ : R.card + B.card = L.card := card_filter_add_card_filter_not _
    omega

end Counting

section Peeling

variable {X : Type*} [MetricSpace X]

open scoped Classical in
private lemma remove_vertex (S : Finset X) (x : X) :
    unitDistNum S ≤ unitDistNum (S.erase x) + (S.filter (fun y => dist x y = 1)).card := by
  let E := fun U : Finset X => U.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  let D := S.filter (fun y => dist x y = 1)
  have sub : E S ⊆ E (S.erase x) ∪ D.image (fun y => s(x,y)) := by
    intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    have hout : s(p.out.1,p.out.2) = p := by rw [Sym2.mk, p.out_eq]
    have hmem : p.out.1 ∈ S ∧ p.out.2 ∈ S := by
      rw [← mk_mem_sym2_iff, hout]
      exact hs
    rw [mem_union]
    by_cases hl : p.out.1 = x
    · right
      exact mem_image.mpr ⟨p.out.2,mem_filter.mpr ⟨hmem.2,by rwa [← hl]⟩,by rwa [← hl]⟩
    by_cases hr : p.out.2 = x
    · right
      exact mem_image.mpr ⟨p.out.1,mem_filter.mpr ⟨hmem.1,by rwa [← hr,dist_comm]⟩,
        by rwa [← hr,Sym2.eq_swap]⟩
    left
    refine mem_filter.mpr ⟨?_,hd⟩
    rw [← hout, mk_mem_sym2_iff]
    exact ⟨mem_erase.mpr ⟨hl,hmem.1⟩,mem_erase.mpr ⟨hr,hmem.2⟩⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

/-- Passing to minimum out-degree loses no extra logarithm. Select the
same number of unit neighbors at each vertex, then delete a vertex of
minimum degree and apply induction to the smaller configuration. -/
theorem peel {n : ℕ} {D : ℝ}
    (h : ∀ S : Finset X, S.card ≤ n → S.Nonempty → ∀ d : ℕ, ∀ N : X → Finset X,
      (∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1) → (d : ℝ) ≤ D) :
    ∀ S : Finset X, S.card ≤ n → (unitDistNum S : ℝ) ≤ D * S.card := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [unitDistNum]
    let G := fun y : X => S.filter fun z => dist y z = 1
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun z => (G z).card) hne
    have sel : ∀ y ∈ S, ∃ U : Finset X,
        U ⊆ S ∧ U.card = (G x).card ∧ ∀ z ∈ U, dist y z = 1 := by
      intro y hy
      obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq (hmin y hy)
      exact ⟨U, hU.trans (filter_subset _ _), hcard, fun _ hz => (mem_filter.mp (hU hz)).2⟩
    choose! N hN using sel
    have low := h S hs hne (G x).card N hN
    have rest := ih (S.erase x) (erase_ssubset hx) (card_erase_le.trans hs)
    calc
      _ ≤ (unitDistNum (S.erase x) : ℝ) + (G x).card := by exact_mod_cast remove_vertex S x
      _ ≤ D * (S.erase x).card + D := add_le_add rest low
      _ = D * S.card := by
        have hcard : ((S.erase x).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hx
        rw [← hcard, mul_add, mul_one]

end Peeling

/-- Convert the cubic path estimate into a linear degree estimate. -/
private lemma degree_estimate (n d a b : ℕ) (L A B : ℝ)
    (hn : 1 ≤ (n : ℝ)) (hl : 1 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (d-2)^3 ≤ a + b + n*(2*⌊Real.sqrt (L^3)⌋₊^2))
    (h₁ : (a : ℝ) ≤ A*n*L^3) (h₂ : (b : ℝ) ≤ B*n*L^3) :
    (d : ℝ) ≤ (A+B+4) * ((n : ℝ)^(1/3 : ℝ) * L) := by
  have hl0 : 0 ≤ L := by linarith
  have hm : (⌊Real.sqrt (L^3)⌋₊ : ℝ)^2 ≤ L^3 := by
    calc
      _ ≤ (Real.sqrt (L^3))^2 :=
        pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg _)) _
      _ = L^3 := Real.sq_sqrt (by positivity)
  have hc : (A+B+2) ≤ (A+B+2)^3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ A+B+2 by linarith) (show 1 ≤ (3 : ℕ) by decide)
  have hu : (n : ℝ) * (2 * (⌊Real.sqrt (L^3)⌋₊ : ℝ)^2) ≤ (n : ℝ) * (2 * L^3) := by gcongr
  have ht : (A+B+2)*((n : ℝ)*L^3) ≤ (A+B+2)^3*((n : ℝ)*L^3) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hroot : ((n : ℝ)^(1/3 : ℝ))^3 = n := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hd : ((d-2 : ℕ) : ℝ) ≤ (A+B+2)*((n : ℝ)^(1/3 : ℝ)*L) := by
    have hcube : ((d-2 : ℕ) : ℝ)^3 ≤ (a : ℝ) + b + n*(2*(⌊Real.sqrt (L^3)⌋₊ : ℝ)^2) := by
      exact_mod_cast h
    apply le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide) (by positivity)
    rw [mul_pow, mul_pow, hroot]
    linarith only [hcube,h₁,h₂,hu,ht]
  have hdn : (d : ℝ) ≤ ((d-2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show d ≤ d-2+2 by omega)
  have hscale : 1 ≤ (n : ℝ)^(1/3 : ℝ)*L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn (by norm_num)) hl
  linarith only [hd,hdn,hscale]

open Filter Real Asymptotics
open scoped EuclideanGeometry Classical

/-- The four-cycle task. Count simple paths x-y-z-w for which x,z or
y,w have more than t directed two-step connections. All neighbor sets
have the same cardinality, and need not include every unit neighbor. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    let L := log (log (n : ℝ))
    let t := ⌊Real.sqrt (L^3)⌋₊
    ∀ S : Finset (ℝ^3), S.card ≤ n → ∀ d : ℕ, ∀ N : (ℝ^3) → Finset (ℝ^3),
      (∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1) →
      ∀ x ∈ S, ∀ F : Finset ((ℝ^3) × (ℝ^3) × (ℝ^3)),
        (∀ p ∈ F, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1 ∧
          p.2.1 ≠ x ∧ p.2.2 ≠ x ∧ p.2.2 ≠ p.1 ∧
          (t < ((N x).filter (fun v => p.2.1 ∈ N v)).card ∨
           t < ((N p.1).filter (fun v => p.2.2 ∈ N v)).card)) →
        (F.card : ℝ) ≤ A*n*L^3

/-- The six-cycle task. Both two-step multiplicities are small. Within
each nonempty endpoint fiber no t points meet every interior pair. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    let L := log (log (n : ℝ))
    let t := ⌊Real.sqrt (L^3)⌋₊
    ∀ S : Finset (ℝ^3), S.card ≤ n → ∀ d : ℕ, ∀ N : (ℝ^3) → Finset (ℝ^3),
      (∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1) →
      ∀ x ∈ S, ∀ F : Finset ((ℝ^3) × (ℝ^3) × (ℝ^3)),
        (∀ p ∈ F, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1 ∧
          p.2.1 ≠ x ∧ p.2.2 ≠ x ∧ p.2.2 ≠ p.1 ∧
          ((N x).filter (fun v => p.2.1 ∈ N v)).card ≤ t ∧
          ((N p.1).filter (fun v => p.2.2 ∈ N v)).card ≤ t ∧
          ∀ T : Finset (ℝ^3), T.card ≤ t →
            ∃ q ∈ F, q.2.2 = p.2.2 ∧ q.1 ∉ T ∧ q.2.1 ∉ T) →
        (F.card : ℝ) ≤ B*n*L^3

theorem main : H1 → H2 → type_of% @Erdos1085.erdos_1085.variants.upper_d3 := by
  rintro ⟨A,ha,hA⟩ ⟨B,hb,hB⟩
  have hlog : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine IsBigO.of_bound (A+B+4) ?_
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1), hA, hB]
    with n hn hl hu hv
  let L := log (log (n : ℝ))
  let t := ⌊Real.sqrt (L^3)⌋₊
  let D := (A+B+4) * ((n : ℝ)^(1/3 : ℝ) * L)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl' : 1 ≤ L := hl
  have hl₀ : 0 < L := zero_lt_one.trans_le hl'
  have hd : ∀ S : Finset (ℝ^3), S.card ≤ n → (unitDistNum S : ℝ) ≤ D*S.card := by
    apply peel
    intro S hs hne d N hN
    obtain ⟨x,hx⟩ := hne
    obtain ⟨F,G,hF,hG,hcard⟩ := path_split (N := N) (d := d)
      (fun y hy => ⟨(hN y hy).1,(hN y hy).2.1⟩) hx t
    have hcard' : (d-2)^3 ≤ F.card + G.card + n*(2*t^2) :=
      hcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
    exact degree_estimate n d F.card G.card L A B hn' hl' ha hb hcard'
      (hu S hs d N hN x hx F hF) (hv S hs d N hN x hx G hG)
  have hf : Erdos1085.f 3 n ≤ ⌊D*n⌋₊ := by
    unfold Erdos1085.f
    apply ciSup_le'
    intro S
    apply ciSup_le'
    intro hs
    exact Nat.le_floor (by simpa only [hs] using hd S hs.le)
  have hp : 0 ≤ D * n := by unfold D; positivity
  have hf' : (Erdos1085.f 3 n : ℝ) ≤ D * n :=
    (Nat.cast_le.mpr hf).trans (Nat.floor_le hp)
  change ‖(Erdos1085.f 3 n : ℝ)‖ ≤ (A+B+4) * ‖(n : ℝ)^(4/3 : ℝ)*L‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine hf'.trans_eq ?_
  rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one (by positivity)]
  unfold D
  ring

/-- Each unoriented unit edge carries at most two selected incidences. -/
private lemma incidence {X : Type*} [MetricSpace X] {S : Finset X}
    {N : X → Finset X} {d : ℕ}
    (hN : ∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1) :
    S.card * d ≤ (unitDistNum S)*2 := by
  classical
  let E := S.sym2.filter fun p => dist p.out.1 p.out.2 = 1
  let F : Finset (Σ _ : X, X) := S.sigma N
  let g := fun p : (Σ _ : X, X) => s(p.1,p.2)
  have hf : F.card = S.card*d := by
    unfold F
    rw [card_sigma]
    exact (sum_congr rfl (fun y hy => (hN y hy).2.1)).trans (by simp)
  have hmap : (F : Set (Σ _ : X, X)).MapsTo g E := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hs,_,hd⟩ := hN x hx
    refine mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hs hy⟩,?_⟩
    let p := s(x,y)
    have he : s(p.out.1,p.out.2) = s(x,y) := by rw [Sym2.mk,p.out_eq]
    change dist p.out.1 p.out.2 = 1
    rcases Sym2.eq_iff.mp he with h' | h'
    · rw [h'.1,h'.2]; exact hd y hy
    · rw [h'.1,h'.2,dist_comm]; exact hd y hy
  have ht (p : Sym2 X) (_ : p ∈ E) : (F.filter (fun u => g u = p)).card ≤ 2 := by
    let a : (Σ _ : X, X) := ⟨p.out.1,p.out.2⟩
    let b : (Σ _ : X, X) := ⟨p.out.2,p.out.1⟩
    have sub : F.filter (fun u => g u = p) ⊆ {a,b} := by
      rintro ⟨x,y⟩ h
      have e : s(x,y) = s(p.out.1,p.out.2) := by
        rw [show s(p.out.1,p.out.2) = p by rw [Sym2.mk,p.out_eq]]
        exact (mem_filter.mp h).2
      rcases Sym2.eq_iff.mp e with he|he
      · rw [he.1,he.2]; exact mem_insert_self _ _
      · rw [he.1,he.2]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card sub).trans (by simpa using card_insert_le a ({b} : Finset _))
  rw [← hf, card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum ht).trans_eq (by simp [E, unitDistNum])

private lemma at_most_cube {X : Type*} {S : Finset X} {N : X → Finset X} {d : ℕ}
    (hN : ∀ x ∈ S, N x ⊆ S ∧ (N x).card = d) {x : X} (hx : x ∈ S)
    (F : Finset (X × X × X))
    (hf : ∀ p ∈ F, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1) :
    F.card ≤ d^3 := by
  classical
  let W : Finset (Σ _ : X, Σ _ : X, X) := (N x).sigma fun y => (N y).sigma N
  let g : (Σ _ : X, Σ _ : X, X) → X × X × X := fun p => (p.1,p.2.1,p.2.2)
  have sub : F ⊆ W.image g := by
    intro p hp
    obtain ⟨a,b,c⟩ := hf p hp
    exact mem_image.mpr ⟨⟨p.1,p.2.1,p.2.2⟩, mem_sigma.mpr ⟨a,mem_sigma.mpr ⟨b,c⟩⟩,rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans_eq ?_
  simp only [W,card_sigma]
  have inner (y : X) (hy : y ∈ N x) : (∑ z ∈ N y, (N z).card) = d*d := by
    have hy' := (hN x hx).1 hy
    rw [sum_congr rfl (g := fun _ => d) (fun z hz => (hN z ((hN y hy').1 hz)).2)]
    simp [(hN y hy').2]
  rw [sum_congr rfl inner]
  simp only [sum_const,smul_eq_mul,(hN x hx).2]
  ring

private lemma unit_le_extremal (S : Finset (ℝ^3)) : unitDistNum S ≤ Erdos1085.f 3 S.card := by
  unfold Erdos1085.f
  have hu : BddAbove (Set.range (fun T : Finset (ℝ^3) =>
      ⨆ (_ : T.card = S.card), unitDistNum T)) := by
    refine ⟨S.card.choose 2, ?_⟩
    rintro _ ⟨T,rfl⟩
    apply ciSup_le'
    intro h
    simpa only [h] using unitDistNum_le_choose_two T
  exact (by simp : unitDistNum S ≤ ⨆ (_ : S.card = S.card), unitDistNum S).trans
    (le_ciSup hu S)

/-- The two estimates are necessary as well. This uses only incidence
counting and the fact that a system of out-degree d has at most d^3
rooted three-step paths. -/
theorem necessary
    (parent : (fun n ↦ (Erdos1085.f 3 n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (4/3 : ℝ) * log (log n))) : H1 ∧ H2 := by
  obtain ⟨C,hC,h⟩ := parent.exists_pos
  have hlog : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℕ)).and ((hlog.eventually (eventually_ge_atTop 1)).and h.bound))
  let K : ℝ := m + 2*C
  have hk : 0 < K := by unfold K; positivity
  have deg (n : ℕ) (hn : m ≤ n) (S : Finset (ℝ^3)) (hs : S.card ≤ n)
      (d : ℕ) (N : (ℝ^3) → Finset (ℝ^3))
      (hN : ∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1)
      (x : ℝ^3) (hx : x ∈ S) :
      (d : ℝ) ≤ K * ((n : ℝ)^(1/3 : ℝ) * log (log n)) := by
    obtain ⟨hn₂,hnl,_⟩ := hm n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hscale : 1 ≤ (n : ℝ)^(1/3 : ℝ)*log (log n) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn' (by norm_num)) hnl
    by_cases hs' : S.card < m
    · have hd : d ≤ S.card := by
        rw [← (hN x hx).2.1]
        exact card_le_card (hN x hx).1
      have hdm : (d : ℝ) ≤ m := by exact_mod_cast hd.trans hs'.le
      exact hdm.trans ((show (m : ℝ) ≤ K by unfold K; linarith).trans
        (le_mul_of_one_le_right hk.le hscale))
    obtain ⟨hs₂,hsl,hf⟩ := hm S.card (le_of_not_gt hs')
    have hs₁ : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card by omega)
    have hsp : 0 < (S.card : ℝ) := zero_lt_one.trans hs₁
    have hl : 0 < log (log (S.card : ℝ)) := zero_lt_one.trans_le hsl
    have hsle : (S.card : ℝ) ≤ n := by exact_mod_cast hs
    have hlogle := Real.log_le_log (Real.log_pos hs₁) (Real.log_le_log hsp hsle)
    have hscale' : (S.card : ℝ)^(1/3 : ℝ) * log (log S.card) ≤
        (n : ℝ)^(1/3 : ℝ) * log (log n) := by
      exact mul_le_mul (Real.rpow_le_rpow hsp.le hsle (by norm_num)) hlogle hl.le (by positivity)
    change ‖(Erdos1085.f 3 S.card : ℝ)‖ ≤ C * ‖(S.card : ℝ)^(4/3 : ℝ)*log (log S.card)‖ at hf
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)] at hf
    have he : (unitDistNum S : ℝ) ≤ C * ((S.card : ℝ)^(4/3 : ℝ)*log (log S.card)) :=
      (Nat.cast_le.mpr (unit_le_extremal S)).trans hf
    have hd : (S.card : ℝ)*d ≤ (unitDistNum S : ℝ)*2 := by exact_mod_cast incidence hN
    have hdd : (d : ℝ) ≤ 2*C*((S.card : ℝ)^(1/3 : ℝ) * log (log S.card)) := by
      apply le_of_mul_le_mul_left _ hsp
      rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one hsp.ne'] at he
      linarith only [hd,he]
    exact hdd.trans (mul_le_mul (show 2*C ≤ K by unfold K; linarith [Nat.cast_nonneg (α := ℝ) m])
      hscale' (by positivity) hk.le)
  have bound (n : ℕ) (hn : m ≤ n) (S : Finset (ℝ^3)) (hs : S.card ≤ n)
      (d : ℕ) (N : (ℝ^3) → Finset (ℝ^3))
      (hN : ∀ y ∈ S, N y ⊆ S ∧ (N y).card = d ∧ ∀ z ∈ N y, dist y z = 1)
      (x : ℝ^3) (hx : x ∈ S) (F : Finset ((ℝ^3) × (ℝ^3) × (ℝ^3)))
      (hf : ∀ p ∈ F, p.1 ∈ N x ∧ p.2.1 ∈ N p.1 ∧ p.2.2 ∈ N p.2.1) :
      (F.card : ℝ) ≤ K^3*n*log (log n)^3 := by
    have hc : (F.card : ℝ) ≤ (d : ℝ)^3 := by
      exact_mod_cast at_most_cube (d := d) (N := N)
        (fun y hy => ⟨(hN y hy).1,(hN y hy).2.1⟩) hx F hf
    refine (hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (deg n hn S hs d N hN x hx) 3)).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num [mul_assoc]
  constructor
  · refine ⟨K^3,by positivity,eventually_atTop.mpr ⟨m,?_⟩⟩
    intro n hn L t S hs d N hN x hx F hf
    exact bound n hn S hs d N hN x hx F fun p hp =>
      ⟨(hf p hp).1,(hf p hp).2.1,(hf p hp).2.2.1⟩
  · refine ⟨K^3,by positivity,eventually_atTop.mpr ⟨m,?_⟩⟩
    intro n hn L t S hs d N hN x hx F hf
    exact bound n hn S hs d N hN x hx F fun p hp =>
      ⟨(hf p hp).1,(hf p hp).2.1,(hf p hp).2.2.1⟩

end OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R2

