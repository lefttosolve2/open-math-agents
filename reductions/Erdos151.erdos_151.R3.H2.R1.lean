import OMAReductions.R_Erdos151_erdos_151_R3

/-
Further reduction of the obstruction of @ellisjr in R3. At u, d=deg(u),
write h=H(n). For each neighbour v, at most h-d outside vertices have
v as their only common neighbour with u. Counting two-step walks now
charges the degrees inside the link, all excess over two at distance
two, and all degree shortfalls to the same inequality. At h=9 the
obstructed link forces n at most 35. A kernel-checked circulant graph
of Kalbfleisch excludes this entire threshold. The classical size
lower bound only uses the Ramsey witness, not the equality R(3,9)=36.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- The remaining case with a vertex of degree h-1. -/
def H1 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let h := Erdos151.H (m+1)
  let V := fun x => univ.filter (G.Adj x)
  let links := fun u y => ((V u).filter (G.Adj y)).card
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < h) →
  12 ≤ h →
  Erdos151.H m < h →
  (∀ v, (univ.filter (G.Adj v)).card < h) →
  (∀ A B : Finset (Fin (m+1)), B.Nonempty → A ⊆ B →
    (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
    A.card + Erdos151.H (m+1 - B.card) < h) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
    (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
    ∃ R : SimpleGraph (Fin (m+1)), R ≤ G ∧ R.CliqueFree 3 ∧
      ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m+1))) ∧
        ∀ q : Finset (Fin (m+1)), q.Nonempty →
          Maximal (fun t : Finset (Fin (m+1)) =>
            t ⊆ N ∧ G.IsClique (t : Set (Fin (m+1)))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
  (∀ u, 2*(m+1) + (V u).card^2 + (∑ y ∈ V u, links u y) +
    (∑ y ∈ univ.filter (fun y => y ≠ u ∧ ¬ G.Adj u y), (links u y - 2)) +
    (∑ x ∈ V u, (h-1-(V x).card)) ≤ 2 + 2*h*(V u).card) →
  (∃ v, (V v).card + 1 = h) →
  G.cliqueTransversalNumber ≤ (m+1) - h

/-- The remaining case where all degrees are at most h-2. -/
def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let h := Erdos151.H (m+1)
  let V := fun x => univ.filter (G.Adj x)
  let links := fun u y => ((V u).filter (G.Adj y)).card
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < h) →
  12 ≤ h →
  Erdos151.H m < h →
  (∀ v, (univ.filter (G.Adj v)).card < h) →
  (∀ A B : Finset (Fin (m+1)), B.Nonempty → A ⊆ B →
    (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
    A.card + Erdos151.H (m+1 - B.card) < h) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
    (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
    ∃ R : SimpleGraph (Fin (m+1)), R ≤ G ∧ R.CliqueFree 3 ∧
      ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m+1))) ∧
        ∀ q : Finset (Fin (m+1)), q.Nonempty →
          Maximal (fun t : Finset (Fin (m+1)) =>
            t ⊆ N ∧ G.IsClique (t : Set (Fin (m+1)))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
  (∀ u, 2*(m+1) + (V u).card^2 + (∑ y ∈ V u, links u y) +
    (∑ y ∈ univ.filter (fun y => y ≠ u ∧ ¬ G.Adj u y), (links u y - 2)) +
    (∑ x ∈ V u, (h-1-(V x).card)) ≤ 2 + 2*h*(V u).card) →
  (∀ v, (V v).card + 1 < h) →
  G.cliqueTransversalNumber ≤ (m+1) - h

section Counting
variable {n h : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def N (u : Fin n) := univ.filter (G.Adj u)
private noncomputable def c (u y : Fin n) := ((N G u).filter (G.Adj y)).card

private lemma memN {u y : Fin n} : y ∈ N G u ↔ G.Adj u y := by simp [N]

private lemma csum (u : Fin n) (S : Finset (Fin n)) :
    ∑ y ∈ S, c G u y = ∑ x ∈ N G u, (S.filter (G.Adj x)).card := by
  have eq (x : Fin n) (T : Finset (Fin n)) :
      (T.filter (G.Adj x)).card = ∑ z ∈ T, if G.Adj x z then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [c, eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]

/-- For any set A of neighbours of u, at most h-d+|A|-1 neighbours
of v outside N(u) have all their common neighbours with u inside A.
Only the part of A outside N(v) actually has to be charged. -/
private lemma charge (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (u v : Fin n) (A W : Finset (Fin n)) (ha : A ⊆ N G u)
    (hw : ∀ y ∈ W, ¬ G.Adj u y ∧ G.Adj v y ∧
      ∀ x, G.Adj u x → ¬ G.Adj v x → G.Adj x y → x ∈ A) :
    (N G u).card + W.card < h + A.card := by
  let C := (univ.filter fun y => ¬ G.Adj u y ∧ y ∉ W) ∪ A
  have hc := cover u v C (by
    intro x y hx hx' hy hy' he
    by_cases h : y ∈ W
    · exact Or.inl (mem_union_right _ ((hw y h).2.2 x hx hx' he))
    · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hy',h⟩)))
  have hdis : Disjoint (N G u) W :=
    disjoint_left.mpr fun _ hn hw' => (hw _ hw').1 ((memN G).mp hn)
  have cnt : ((N G u \ A) ∪ W).card < h := by
    refine lt_of_le_of_lt (card_le_card ?_) hc
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      have hj := (memN G).mp hx
      refine ⟨.inl hj,fun hh => ?_⟩
      exact (mem_filter.mp ((mem_union.mp hh).resolve_right he)).2.1 hj
    · have he : x ∉ A := fun hx' => disjoint_left.mp hdis (ha hx') hx
      refine ⟨.inr (hw x hx).2.1,fun hh => ?_⟩
      exact (mem_filter.mp ((mem_union.mp hh).resolve_right he)).2.2 hx
  rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset hdis),
    card_sdiff_of_subset ha] at cnt
  have := card_le_card ha
  omega

private noncomputable def singles (u : Fin n) :=
  univ.filter fun y => y ≠ u ∧ ¬ G.Adj u y ∧ c G u y = 1

private lemma single_bound (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (u : Fin n) : (singles G u).card ≤ (N G u).card * (h - (N G u).card) := by
  have he : (singles G u).card = ∑ y ∈ singles G u, c G u y := by
    symm
    simpa using (sum_congr (s₁ := singles G u) (s₂ := singles G u) (f := c G u)
      (g := fun _ => 1) rfl (fun y hy => (mem_filter.mp hy).2.2.2))
  rw [he, csum]
  refine (sum_le_sum (g := fun _ => h - (N G u).card) ?_).trans_eq (by simp)
  intro x hx
  let W := (singles G u).filter (G.Adj x)
  have hb := charge G cover u x {x} W (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    obtain ⟨_,_,hn,hc⟩ := mem_filter.mp hs
    refine ⟨hn,hxy,?_⟩
    intro z hz _ hzy
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨hx,hxy.symm⟩
    have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
    rw [hw,mem_singleton] at h1 h2
    exact mem_singleton.mpr (h2.trans h1.symm))
  rw [card_singleton] at hb
  change W.card ≤ _
  omega

private noncomputable def outer (u : Fin n) := univ.filter (fun y => y ≠ u ∧ ¬ G.Adj u y)

private lemma reach (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (u : Fin n) : 2*n + (∑ y ∈ N G u, c G u y) +
      (∑ y ∈ outer G u, (c G u y - 2)) + (N G u).card ≤
      (∑ y, c G u y) + 2 + 2*(N G u).card + (singles G u).card := by
  have ht (y : Fin n) :
      2 + (if y ∈ N G u then c G u y else 0) +
        (if y ∈ outer G u then c G u y - 2 else 0) +
        (if y = u then (N G u).card else 0) ≤
      c G u y + (if y = u then 2 else 0) + (if y ∈ N G u then 2 else 0) +
        (if y ∈ singles G u then 1 else 0) := by
    by_cases hy : y = u
    · subst y
      have hc : c G u u = (N G u).card := by
        unfold c
        rw [filter_true_of_mem (fun _ hj => (memN G).mp hj)]
      simp [outer,singles,memN,hc,Nat.add_comm]
    by_cases h : G.Adj u y
    · simp [outer, singles, memN, h, hy, Nat.add_comm]
    obtain ⟨w,hw,hw'⟩ := diam u y (Ne.symm hy) h
    have hp : 0 < c G u y := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨(memN G).mpr hw,hw'⟩⟩
    simp [outer,singles,memN,hy,h]
    split <;> omega
  have hs := sum_le_sum (s := univ) (fun y _ => ht y)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, filter_mem_eq_inter, univ_inter, mul_one] at hs
  have he : (univ.filter fun y : Fin n => y = u) = {u} := by ext; simp
  simpa [he,Nat.mul_comm 2] using hs

/-- Shortfalls in neighbouring degrees, links at u and coincidences
beyond the second at distance two all use up the same budget. -/
private lemma budget (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ v, (N G v).card < h) (u : Fin n) :
    2*n + (N G u).card^2 + (∑ y ∈ N G u, c G u y) +
      (∑ y ∈ outer G u, (c G u y - 2)) +
      (∑ x ∈ N G u, (h-1-(N G x).card)) ≤ 2+2*h*(N G u).card := by
  have hreach := reach G diam u
  rw [csum G u univ] at hreach
  have hdeg : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) +
      ∑ x ∈ N G u, (h-1-(N G x).card) = (N G u).card*(h-1) := by
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (h-1)
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (h-1-(N G x).card) = h-1
      have := deg x
      omega
    · simp
  have hs := single_bound G cover u
  have hd := deg u
  rw [Nat.mul_sub, Nat.mul_one] at hdeg
  rw [Nat.mul_sub] at hs
  have hdm := Nat.mul_le_mul_left (N G u).card hd.le
  have hdm' := Nat.mul_le_mul_left (N G u).card (show 1 ≤ h by omega)
  rw [Nat.mul_one] at hdm'
  rw [pow_two, mul_assoc 2 h, mul_comm h (N G u).card]
  omega

/-- In an obstructed link there are at least eight nonisolated vertices.
The excess of at least two above degree two contributes at least three
to the sum beyond the first neighbour of each nonisolated vertex. -/
private lemma eleven (u : Fin n) (U : Finset (Fin n))
    (h8 : 8 ≤ ((U.filter (G.Adj u)).filter fun x =>
      ∃ y ∈ U.filter (G.Adj u), G.Adj x y).card)
    (hex : 2 ≤ ∑ x ∈ U.filter (G.Adj u),
      (((U.filter (G.Adj u)).filter (G.Adj x)).card - 2)) :
    11 ≤ ∑ x ∈ N G u, c G u x := by
  classical
  let S := U.filter (G.Adj u)
  let f := fun x => (S.filter (G.Adj x)).card
  have hp : 8 ≤ (S.filter fun x => 0 < f x).card := by
    refine h8.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hx,y,hy,hadj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hadj⟩⟩⟩
  have large : ∃ x ∈ S, 2 < f x := by
    by_contra! ht
    have hz : (∑ x ∈ S, (f x - 2)) = 0 :=
      sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (ht x hx))
    change 2 ≤ ∑ x ∈ S, (f x - 2) at hex
    omega
  obtain ⟨x,hx,ht⟩ := large
  have hs : (∑ y ∈ S, ((if 0 < f y then 1 else 0) + (f y - 2))) <
      ∑ y ∈ S, f y := by
    refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x,hx,?_⟩ <;> split <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hs
  change 2 ≤ ∑ x ∈ S, (f x - 2) at hex
  have hsub : S ⊆ N G u := filter_subset_filter _ (subset_univ _)
  have step : (∑ y ∈ S, f y) ≤ ∑ y ∈ N G u, c G u y := by
    refine (sum_le_sum (g := c G u) (fun y _ => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    exact card_le_card (filter_subset_filter _ hsub)
  omega

end Counting

namespace R35

-- Source: J. G. Kalbfleisch (1966), circulant C_35(1,7,11,16).
-- See J. Goedgebeur, Generation Algorithms for Mathematical and Chemical
-- Problems, Figure 5.5 and the preceding text:
-- https://people.cs.kuleuven.be/~jan.goedgebeur/Thesis_Jan_Goedgebeur.pdf#page=181
-- The mask has bits 1, 7, 11, 16, 19, 24, 28, 34 set.
private def edge (x y : ℕ) : Bool :=
  Nat.testBit 17465673858 (x - y + (y - x))

/-- To exclude k pairwise compatible candidates, either skip the head
or select it and retain only candidates compatible with it. -/
private def check (keep : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, k, xs => decide (xs.length < k)
  | _+1, k, [] => decide (0 < k)
  | n+1, k, x::xs =>
    if xs.length < k - 1 then true
    else check keep n k xs && check keep n (k-1) (xs.filter (keep x))

private theorem triangles : check edge 35 3 (List.range 35) = true := by decide +kernel

set_option maxHeartbeats 3800000 in
private theorem independent : check (fun x y => !edge x y) 35 9 (List.range 35) = true := by
  decide +kernel

/-- Soundness of the finite search. Its fuel can be arbitrary; when it is
exhausted only a strict bound on the number of candidates is accepted. -/
private theorem sound {keep : ℕ → ℕ → Bool} {n k : ℕ} {xs : List ℕ}
    (ok : check keep n k xs = true) (s : Finset ℕ)
    (sub : ∀ x ∈ s, x ∈ xs)
    (pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → keep x y = true) :
    s.card < k := by
  have size {ys : List ℕ} {t : Finset ℕ} (inc : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length :=
    (Finset.card_le_card (show t ⊆ ys.toFinset from
      fun x h => List.mem_toFinset.mpr (inc x h))).trans (List.toFinset_card_le ys)
  induction n generalizing k xs s with
  | zero =>
    rw [check, decide_eq_true_eq] at ok
    exact (size sub).trans_lt ok
  | succ n ih =>
    have hsize := size sub
    cases xs with
    | nil =>
      rw [check, decide_eq_true_eq] at ok
      simp only [List.length_nil] at hsize
      omega
    | cons x xs =>
      rw [check] at ok
      simp only [List.length_cons] at hsize
      split at ok
      · omega
      obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp ok
      have tail (y : ℕ) (hy : y ∈ s) (hne : y ≠ x) : y ∈ xs :=
        (List.mem_cons.mp (sub y hy)).resolve_left hne
      by_cases hx : x ∈ s
      · have sub' : ∀ y ∈ s.erase x, y ∈ xs.filter (keep x) := by
          intro y hy
          obtain ⟨hyx,hys⟩ := Finset.mem_erase.mp hy
          exact List.mem_filter.mpr ⟨tail y hys hyx,pair x hx y hys hyx.symm⟩
        have pair' : ∀ y ∈ s.erase x, ∀ z ∈ s.erase x, y ≠ z → keep y z = true :=
          fun y hy z hz => pair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
        have h' := ih yes (s.erase x) sub' pair'
        rw [Finset.card_erase_of_mem hx] at h'
        omega
      · exact ih no s (fun y hy => tail y hy (by rintro rfl; exact hx hy)) pair

/-- Apply the checked bound to any initial segment of the 35 vertices. -/
private theorem on_fin {n k : ℕ} {keep : ℕ → ℕ → Bool}
    (hn : n ≤ 35) (ok : check keep 35 k (List.range 35) = true)
    (s : Finset (Fin n))
    (pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → keep x.val y.val = true) :
    s.card < k := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have h : (s.map e).card < k := by
    apply sound ok
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact List.mem_range.mpr (i.isLt.trans_le hn)
    · intro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact pair i hi j hj (fun h => hne (congrArg e h))
  rwa [Finset.card_map] at h

/-- The lower-bound half of R(3,9) = 36, restricted to the threshold H(n) = 9. -/
theorem low {n : ℕ} (h : Erdos151.H n = 9) : 36 ≤ n := by
  by_contra! hn
  have hle : n ≤ 35 := by omega
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => edge x.val y.val = true
      symm := ⟨by
        intro x y hxy
        change edge x.val y.val = true at hxy
        unfold edge at hxy ⊢
        rwa [Nat.add_comm]⟩
      loopless := ⟨by
        intro x
        unfold edge
        rw [Nat.sub_self]
        decide⟩ }
  have free : G.CliqueFree 3 := by
    intro s hs
    have lt := on_fin hle triangles s
      (fun _ hx _ hy hne => hs.isClique hx hy hne)
    exact lt.ne hs.card_eq
  obtain ⟨s,hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained G free
  have lt : s.card < 9 := by
    apply on_fin hle independent
    intro x hx y hy hne
    have hno : ¬ edge x.val y.val = true := hs.isIndepSet hx hy hne
    simp [hno]
  exact lt.ne (hs.card_eq.trans h)

end R35

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3.H2 := by
  intro high low m G diam cover h10 h11 jump deg guards core
  have hb := budget G cover diam deg
  have h12 : 12 ≤ Erdos151.H (m+1) := by
    obtain ⟨U,hU,hu⟩ := core
    obtain ⟨u,hu'⟩ := hU
    obtain ⟨h8,hex,_⟩ := hu u hu'
    have hdeg : 8 ≤ (N G u).card :=
      h8.trans (card_le_card ((filter_subset _ _).trans (filter_subset_filter _ (subset_univ _))))
    have hd : (N G u).card < Erdos151.H (m+1) := deg u
    by_contra! hlt
    have h9 : Erdos151.H (m+1) = 9 := by omega
    have hn := R35.low h9
    have hd8 : (N G u).card = 8 := by omega
    have hel := eleven G u U h8 hex
    have hh := hb u
    rw [h9, hd8] at hh
    omega
  by_cases h : ∃ v, (N G v).card + 1 = Erdos151.H (m+1)
  · exact high m G diam cover h12 jump deg guards core hb h
  apply low m G diam cover h12 jump deg guards core hb
  intro v
  have hle := deg v
  exact lt_of_le_of_ne hle (fun he => h ⟨v,he⟩)

end OMA.R_Erdos151_erdos_151_R3_H2_R1
