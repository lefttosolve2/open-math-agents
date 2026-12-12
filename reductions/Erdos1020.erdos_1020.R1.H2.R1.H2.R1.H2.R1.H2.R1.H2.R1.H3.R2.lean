import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R2 of step Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @jaredsaintaubin

/-!
# The middle range reduces to a degree inequality on a perfect host

Fix the rank r and the forbidden matching size k. The only host in H2
has exactly rk points. Here matching means perfect matching. Write K
and S for the clique and star sizes on that host, and B for the degree
of its last point in a star centered at the first k-1 points. If F is
a shifted family larger than the star, the proposed estimate is

    (K-S) * (degree of the last point) ≤ B * (K - |F|).

Use H1 twice. First a family below the star stays below it as points
are added. Second, apply the same comparison to the links of successive
last points. Their sizes, divided by the star increments, cannot increase
once the ratio is at most one. Thus H2 supplies one convex combination
of the two constructions bounding the eventual family on every larger
host. Neither application needs a smaller matching result.

H1 is a general statement about shadows, without any matching restriction.
H2 is open. It could be stronger than the ordinary matching inequality.

The two-layer test arose from the interpolation proposal in the Erdős
1020 work by Fable and the subsequent three-row analysis. The shifting
interface comes from the parent reduction, which retains the earlier
proof credits. The restriction map is adapted from @aptimass.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1020.erdos_1020.R2.lean
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2

open Finset Erdos1020
open scoped FinsetFamily Classical
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

/-- The fraction of a star attained by the restriction to the first j
points cannot increase at the next point once it is at most one. -/
def H1 : Prop :=
  ∀ n p s : ℕ, 1 ≤ p →
  ∀ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = p+1) →
    (∀ E ∈ G, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G) →
  ∀ b : Fin n, p+1+s ≤ b.val →
    let N := fun j : ℕ => (G.filter (fun E => E ⊆
        (univ : Finset (Fin n)).filter (fun x => x.val < j))).card
    let S := fun j : ℕ => j.choose (p+1) - (j-s).choose (p+1)
    N b.val ≤ S b.val →
    N (b.val+1) * S b.val ≤ N b.val * S (b.val+1)

/-- A proposed linear upper bound on the last degree on exactly r(s+1)
vertices. For a shifted family this is its minimum vertex degree. -/
def H2 : Prop :=
  ∀ r s : ℕ, 5 ≤ r → 4 ≤ s →
    let t := r*(s+1)
    let K := (t-1).choose r
    let S := t.choose r - (t-s).choose r
    let B := (t-1).choose (r-1) - (t-1-s).choose (r-1)
    ∀ G : Finset (Finset (Fin t)), (∀ E ∈ G, E.card = r) →
      ¬ G.HasHypergraphMatching (s+1) →
      (∀ E ∈ G, ∀ i j : Fin t, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G) →
      S < G.card →
      let D := (G.filter (fun E => ∃ x ∈ E, t-1 ≤ x.val)).card
      G.card * B + (K-S) * D ≤ K * B

lemma project_map {n : ℕ} (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n))
    (he : ∀ x ∈ e, (x : ℕ) < m) :
    (e.preimage (Fin.castLEEmb hmn) (Fin.castLEEmb hmn).injective.injOn).map
      (Fin.castLEEmb hmn) = e := by
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, he x hx⟩, ?_, ?_⟩
    · have : Fin.castLEEmb hmn ⟨x, he x hx⟩ = x := Fin.ext rfl
      rw [this]; exact hx
    · exact Fin.ext rfl

lemma first_fraction {A B D S K : ℕ} (hA : A ≤ K) (hS : S < A)
    (test : (K-S)*D ≤ (K-A)*B) :
    D ≤ B ∧ A*B ≤ (B-D)*K+D*S := by
  have h : D ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K-S by omega)
    exact test.trans (Nat.mul_le_mul_right B (by omega))
  refine ⟨h,?_⟩
  zify [h,hA,show S ≤ K by omega] at test ⊢
  linarith

lemma transfer_product {c d a b x y : ℕ} (hc : 0 < c)
    (h : x*c ≤ a*d) (g : a*b ≤ c*y) : x*b ≤ d*y := by
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    x*b*c = x*c*b := by ring
    _ ≤ a*d*b := Nat.mul_le_mul_right b h
    _ = a*b*d := by ring
    _ ≤ c*y*d := Nat.mul_le_mul_right d g
    _ = d*y*c := by ring

lemma fraction_one {a b x y : ℕ} (hb : 0 < b) (h : x*b ≤ y*a) (h0 : y ≤ b) : x ≤ a :=
  Nat.le_of_mul_le_mul_right
    (h.trans ((Nat.mul_le_mul_right _ h0).trans_eq (Nat.mul_comm _ _))) hb

set_option maxHeartbeats 5500000 in
lemma compare_hosts (relative : H1) (degree : H2)
    (N R S : ℕ) (hR : 5 ≤ R) (hS : 4 ≤ S) (hN : R*(S+1) < N)
    (F : Finset (Finset (Fin N))) (huF : ∀ E ∈ F, E.card = R)
    (hfF : ¬ F.HasHypergraphMatching (S+1))
    (hdF : ∀ E ∈ F, ∀ i j : Fin N, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) :
    F.card ≤ max ((R*(S+1)-1).choose R) (N.choose R - (N-S).choose R) := by
  let first (n j : ℕ) := (univ : Finset (Fin n)).filter (fun x => x.val < j)
  let star (r s m : ℕ) := m.choose r - (m-s).choose r
  let Down {n : ℕ} (G : Finset (Finset (Fin n))) :=
    ∀ E ∈ G, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G
  let pref {n : ℕ} (G : Finset (Finset (Fin n))) (m : ℕ) :=
    G.filter (fun E => E ⊆ first n m)
  let link {n : ℕ} (G : Finset (Finset (Fin n))) (b : Fin n) :=
    ((first n b.val).powerset).filter (fun T => insert b T ∈ G)
  have first_mono {n a b : ℕ} (hab : a ≤ b) : first n a ⊆ first n b := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 hab⟩
  have relative_step {n s p : ℕ} {G : Finset (Finset (Fin n))} (hd : Down G) (hp : 1 ≤ p)
      (hu : ∀ E ∈ G, E.card = p+1) (b : Fin n) (hm : p+1+s ≤ b.val)
      (hc : (pref G b.val).card ≤ star (p+1) s b.val) :
      (pref G (b.val+1)).card * star (p+1) s b.val ≤
        (pref G b.val).card * star (p+1) s (b.val+1) :=
    relative n p s hp G hu hd b hm hc
  have mem_link {n : ℕ} {G : Finset (Finset (Fin n))} {b : Fin n} {T : Finset (Fin n)} :
      T ∈ link G b ↔ T ⊆ first n b.val ∧ insert b T ∈ G := by
    simp only [link,mem_filter,mem_powerset]

  have before {n : ℕ} {T : Finset (Fin n)} {b : Fin n} (h : T ⊆ first n b.val) : b ∉ T :=
    fun hb => Nat.lt_irrefl _ (mem_filter.mp (h hb)).2

  have link_size {n p : ℕ} {G : Finset (Finset (Fin n))} (b : Fin n) (hu : ∀ E ∈ G, E.card = p+1) :
      ∀ T ∈ link G b, T.card = p := by
    intro T ht
    obtain ⟨hs,hg⟩ := mem_link.mp ht
    have hc := hu _ hg
    rwa [card_insert_of_notMem (before hs),Nat.succ_inj] at hc

  have prefix_link {n : ℕ} {G : Finset (Finset (Fin n))} (hs : Down G) (b c : Fin n) (hbc : b < c) :
      pref (link G c) b.val ⊆ link G b := by
    intro E he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    have h := (mem_link.mp he)
    have h0 : b ∉ E := before hb
    have h1 : c ∉ E := before h.1
    have ht := hs _ h.2 b c hbc (by simp [h0,ne_of_lt hbc]) (mem_insert_self _ _)
    have eq : (insert c E ∪ {b}) \ {c} = insert b E := by
      ext i
      by_cases h : i = c
      · subst i; simp [ne_of_gt hbc,h1]
      simp [h]
    exact mem_link.mpr ⟨hb,eq ▸ ht⟩

  have link_down {n : ℕ} {G : Finset (Finset (Fin n))} (b : Fin n) (hs : Down G) : Down (link G b) := by
    intro E he i j hij hi hj
    obtain ⟨h,hg⟩ := mem_link.mp he
    have hjb : j < b := (mem_filter.mp (h hj)).2
    have hib := hij.trans hjb
    have hc := hs _ hg i j hij (by simp [hi,ne_of_lt hib]) (mem_insert_of_mem hj)
    refine mem_link.mpr ⟨?_,?_⟩
    · intro x hx
      rcases mem_union.mp (mem_sdiff.mp hx).1 with hm|hm
      · exact h hm
      rw [mem_singleton] at hm
      subst x
      exact mem_filter.mpr ⟨mem_univ _,hib⟩
    have eq : (insert b E ∪ {i}) \ {j} = insert b ((E ∪ {i}) \ {j}) := by
      ext x
      by_cases k : x = b
      · subst x; simp [ne_of_gt hjb]
      simp [k]
    exact eq ▸ hc

  have pref_step {n : ℕ} (G : Finset (Finset (Fin n))) (b : Fin n) :
      (pref G (b.val+1)).card = (pref G b.val).card + (link G b).card := by
    have he : pref G (b.val+1) = pref G b.val ∪ (link G b).image (insert b) := by
      ext E
      constructor
      · intro h
        obtain ⟨hg,hs⟩ := mem_filter.mp h
        by_cases hv : b ∈ E
        · refine mem_union_right _ (mem_image.mpr ⟨E.erase b,mem_link.mpr ⟨?_,?_⟩,
            insert_erase hv⟩)
          · intro x hx
            obtain ⟨hne,he⟩ := mem_erase.mp hx
            have hlt : x.val < b.val+1 := (mem_filter.mp (hs he)).2
            have ne : x.val ≠ b.val := fun h => hne (Fin.ext h)
            exact mem_filter.mpr ⟨mem_univ _,by omega⟩
          rwa [insert_erase hv]
        refine mem_union_left _ (mem_filter.mpr ⟨hg,?_⟩)
        intro x hx
        have le : x.val < b.val+1 := (mem_filter.mp (hs hx)).2
        have ne : x.val ≠ b.val := fun h => hv (Fin.ext h ▸ hx)
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      intro h
      rcases mem_union.mp h with h|h
      · obtain ⟨hg,hb⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hg,hb.trans (first_mono (Nat.le_succ _))⟩
      obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hg⟩ := mem_link.mp ht
      exact mem_filter.mpr ⟨hg,insert_subset (mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩)
        (hs.trans (first_mono (Nat.le_succ _)))⟩
    have dis : Disjoint (pref G b.val) ((link G b).image (insert b)) := by
      apply disjoint_left.mpr
      intro E he h
      obtain ⟨T,_,rfl⟩ := mem_image.mp h
      exact before (mem_filter.mp he).2 (mem_insert_self _ _)
    rw [he,card_union_of_disjoint dis,card_image_of_injOn]
    intro A ha B hb hab
    simpa only [erase_insert (before (mem_link.mp ha).1),erase_insert (before (mem_link.mp hb).1)]
      using congrArg (fun D : Finset (Fin n) => D.erase b) hab

  have star_step {p s m : ℕ} (hm : s ≤ m) :
      star (p+1) s (m+1) = star (p+1) s m + star p s m := by
    unfold star
    rw [show m+1-s=m-s+1 by omega,Nat.choose_succ_succ',Nat.choose_succ_succ']
    have := Nat.choose_le_choose p (Nat.sub_le m s)
    have := Nat.choose_le_choose (p+1) (Nat.sub_le m s)
    omega

  have star_pos {r s m : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : r+s ≤ m) : 0 < star r s m := by
    obtain ⟨p,rfl⟩ : ∃ p, r=p+1 := ⟨r-1,by omega⟩
    unfold star
    have h0 := Nat.choose_le_choose (p+1) (show m-s+1 ≤ m by omega)
    have h1 := Nat.choose_pos (show p ≤ m-s by omega)
    rw [Nat.choose_succ_succ'] at h0
    omega

  have link_step {n r s : ℕ} {G : Finset (Finset (Fin n))} (hd : Down G) (hub : ∀ E ∈ G, E.card = r)
      (hr : 3 ≤ r) (b c : Fin n) (hbc : c.val = b.val+1)
      (hm : r-1+s ≤ b.val)
      (hc : (link G b).card ≤ star (r-1) s b.val) :
      (link G c).card * star (r-1) s b.val ≤
        (link G b).card * star (r-1) s c.val := by
    obtain ⟨p,rfl⟩ : ∃ p, r = p+1+1 := ⟨r-2,by omega⟩
    simp only [Nat.add_sub_cancel] at hc hm ⊢
    have hle : (pref (link G c) b.val).card ≤ (link G b).card :=
      card_le_card (prefix_link hd b c (by change b.val < c.val; omega))
    have rr := relative_step (link_down c hd) (by omega : 1 ≤ p) (link_size c hub)
      b hm (hle.trans hc)
    have he : pref (link G c) (b.val+1) = link G c := by
      apply filter_true_of_mem
      intro E hE
      rw [← hbc]
      exact (mem_link.mp hE).1
    rw [he,← hbc] at rr
    exact rr.trans (Nat.mul_le_mul_right _ hle)

  have link_telescope {n r s : ℕ} {G : Finset (Finset (Fin n))} (hd : Down G) (hu : ∀ E ∈ G, E.card = r)
      (hr : 3 ≤ r) (hs : 1 ≤ s) (b : Fin n) (hm : r-1+s ≤ b.val)
      (hc : (link G b).card ≤ star (r-1) s b.val) (c : Fin n) (hbc : b ≤ c) :
      (link G c).card * star (r-1) s b.val ≤
        (link G b).card * star (r-1) s c.val := by
    have h0 := star_pos (by omega : 1 ≤ r-1) hs hm
    obtain ⟨j,hj⟩ := c
    change b.val ≤ j at hbc
    induction j, hbc using Nat.le_induction with
    | base => exact le_rfl
    | succ j hle ih =>
      let d : Fin n := ⟨j,by omega⟩
      have prev : (link G d).card * star (r-1) s b.val ≤ (link G b).card * star (r-1) s j :=
        ih d.isLt
      have hm' : r-1+s ≤ d.val := hm.trans hle
      have h1 := link_step hd hu hr d ⟨j+1,hj⟩ rfl hm' (fraction_one h0 prev hc)
      rw [Nat.mul_comm (link G b).card] at prev
      exact (transfer_product (star_pos (by omega : 1 ≤ r-1) hs hm') h1 prev).trans_eq
        (Nat.mul_comm _ _)

  have prefix_le {n r s m : ℕ} {G : Finset (Finset (Fin n))} (hd : Down G) (hu : ∀ E ∈ G, E.card = r)
      (hr : 2 ≤ r) (hs : 1 ≤ s) (hm : r+s ≤ m) (hc : (pref G m).card ≤ star r s m)
      {l : ℕ} (hl : m ≤ l) (hn : l ≤ n) : (pref G l).card ≤ star r s l := by
    obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1,by omega⟩
    induction l, hl using Nat.le_induction with
    | base => exact hc
    | succ l hl ih =>
      let v : Fin n := ⟨l,hn⟩
      have hlow : p+1+s ≤ v.val := hm.trans hl
      have h := ih (by omega)
      exact fraction_one (star_pos (by omega : 1 ≤ p+1) hs hlow)
        (relative_step hd (by omega) hu v hlow h) h

  have affine_lift {n r s : ℕ} {G : Finset (Finset (Fin n))} (hd : Down G) (hu : ∀ E ∈ G, E.card = r)
      (hr : 3 ≤ r) (hs : 1 ≤ s) (b : Fin n) (hm : r-1+s ≤ b.val)
      (hc : (link G b).card ≤ star (r-1) s b.val) (K : ℕ)
      (start : (pref G (b.val+1)).card * star (r-1) s b.val ≤
         (star (r-1) s b.val - (link G b).card)*K +
           (link G b).card * star r s (b.val+1))
      {j : ℕ} (hb : b.val+1 ≤ j) (hj : j ≤ n) :
      (pref G j).card * star (r-1) s b.val ≤
        (star (r-1) s b.val - (link G b).card)*K + (link G b).card * star r s j := by
    obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1,by omega⟩
    induction j, hb using Nat.le_induction with
    | base => exact start
    | succ j hl ih =>
      let d : Fin n := ⟨j,hj⟩
      have h0 := ih (by omega)
      have step := link_telescope hd hu hr hs b hm hc d (by change b.val ≤ j; omega)
      have hh : (pref G (j+1)).card = (pref G j).card + (link G d).card := pref_step G d
      change (link G d).card * _ ≤ _ * star _ _ j at step
      simp only [Nat.add_sub_cancel] at step h0 ⊢
      rw [hh,star_step (by omega),Nat.add_mul,Nat.mul_add,← add_assoc]
      exact Nat.add_le_add h0 step

  have pref_self {n : ℕ} (G : Finset (Finset (Fin n))) : pref G n = G := by
    apply filter_true_of_mem
    intro E _ x _
    exact mem_filter.mpr ⟨mem_univ _,x.isLt⟩

  have restrict {n t r s : ℕ} (ht : t ≤ n) (G : Finset (Finset (Fin n))) (hd : Down G) (hu : ∀ E ∈ G, E.card = r)
      (hf : ¬ G.HasHypergraphMatching (s+1)) :
      ∃ H : Finset (Finset (Fin t)), (∀ E ∈ H, E.card = r) ∧
        ¬ H.HasHypergraphMatching (s+1) ∧ Down H ∧
        ∀ j, j ≤ t → (pref H j).card = (pref G j).card := by
    let e := Fin.castLEEmb ht
    let H : Finset (Finset (Fin t)) := univ.filter fun E => E.map e ∈ G
    have hh {E : Finset (Fin t)} : E ∈ H ↔ E.map e ∈ G := by simp [H]
    have hin {x : Fin t} {A : Finset (Fin t)} : e x ∈ A.map e ↔ x ∈ A := by simp
    refine ⟨H,?_,?_,?_,?_⟩
    · intro E he
      rw [← card_map e,hu _ (hh.mp he)]
    · rintro ⟨M,hM,hc,hdis⟩
      let emb := (Finset.mapEmbedding e).toEmbedding
      refine hf ⟨M.map emb,?_,by rw [card_map,hc],?_⟩
      · intro D hD
        obtain ⟨A,ha,rfl⟩ := mem_map.mp hD
        exact hh.mp (hM ha)
      intro A ha B hb hab
      obtain ⟨X,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨Y,hy,rfl⟩ := mem_map.mp hb
      exact (disjoint_map e).mpr (hdis hx hy (fun eq => hab (congrArg emb eq)))
    · intro E he i j hij hi hj
      have h := hd _ (hh.mp he) (e i) (e j) hij (fun h => hi (hin.mp h)) (hin.mpr hj)
      apply hh.mpr
      rw [Finset.map_sdiff,Finset.map_union,Finset.map_singleton,Finset.map_singleton]
      exact h
    intro j hj
    let emb := (Finset.mapEmbedding e).toEmbedding
    rw [← card_map emb]
    congr 1
    ext E
    constructor
    · intro h
      obtain ⟨X,hx,rfl⟩ := mem_map.mp h
      obtain ⟨he,hs⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hh.mp he,?_⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hx)).2⟩
    intro h
    obtain ⟨he,hs⟩ := mem_filter.mp h
    let A := E.preimage e e.injective.injOn
    have eq : A.map e = E := project_map t ht E
      (fun x hx => lt_of_lt_of_le (mem_filter.mp (hs hx)).2 hj)
    refine mem_map.mpr ⟨A,mem_filter.mpr ⟨hh.mpr (by rw [eq]; exact he),?_⟩,eq⟩
    intro x hx
    have hxe : e x ∈ E := eq ▸ hin.mpr hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hxe)).2⟩

  let t := R*(S+1)
  let v : Fin N := ⟨t-1,by change t < N at hN; omega⟩
  let K := (t-1).choose R
  let B := star (R-1) S (t-1)
  have ht : t < N := hN
  have hm : R+S ≤ t := by
    unfold t
    have := Nat.le_mul_of_pos_left S (by omega : 0 < R)
    rw [Nat.mul_succ]
    omega
  have hv : v.val+1=t := by change t-1+1=t; omega
  have hv' : R-1+S ≤ v.val := by change R-1+S ≤ t-1; omega
  have hbp : 0 < B := star_pos (by omega : 1 ≤ R-1) (by omega : 1 ≤ S) hv'
  change F.card ≤ max K (star R S N)
  by_cases hsmall : (pref F t).card ≤ star R S t
  · have h0 := prefix_le hdF huF (by omega) (by omega) hm hsmall ht.le le_rfl
    rw [pref_self] at h0
    exact h0.trans (le_max_right _ _)
  obtain ⟨H,hhu,hhf,hhd,hh⟩ := restrict ht.le F hdF huF hfF
  have hsize : H.card = (pref F t).card := by simpa only [pref_self] using hh t le_rfl
  have high : star R S t < H.card := by omega
  have test := degree R S hR hS H hhu hhf hhd high
  let D := (H.filter (fun E => ∃ x ∈ E, t-1 ≤ x.val)).card
  change H.card*B + (K-star R S t)*D ≤ K*B at test
  have hcap : H.card ≤ K := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_right _ _).trans test) hbp
  have test' : (K-star R S t)*D ≤ (K-H.card)*B := by
    rw [Nat.sub_mul K H.card B]
    omega
  have bounds := first_fraction hcap high test'
  have link_eq : D = (link F v).card := by
    have he : D+(pref H (t-1)).card = H.card := by
      have h := card_filter_add_card_filter_not (s:=H)
        (fun E : Finset (Fin t) => ∃ x ∈ E, t-1 ≤ x.val)
      have eq : H.filter (fun E => ¬∃ x ∈ E, t-1 ≤ x.val) = pref H (t-1) := by
        ext E
        simp only [pref,first,mem_filter,subset_iff,mem_univ,true_and,not_exists,not_and,
          not_le]
      rw [eq] at h
      exact h
    rw [hsize,hh (t-1) (by omega)] at he
    have hstep := pref_step F v
    rw [hv] at hstep
    change (pref F t).card = (pref F (t-1)).card + (link F v).card at hstep
    omega
  rw [link_eq,hsize] at bounds
  have start : (pref F (v.val+1)).card * star (R-1) S v.val ≤
       (star (R-1) S v.val - (link F v).card)*K +
         (link F v).card * star R S (v.val+1) := by
    rw [hv]
    exact bounds.2
  have res := affine_lift hdF huF (by omega) (by omega) v hv' bounds.1 K start
    (by omega : v.val+1 ≤ N) le_rfl
  rw [pref_self] at res
  let M := max K (star R S N)
  have a : K ≤ M := le_max_left _ _
  have b : star R S N ≤ M := le_max_right _ _
  apply Nat.le_of_mul_le_mul_right _ hbp
  refine res.trans ?_
  have hfin := Nat.add_le_add (Nat.mul_le_mul_left (B-(link F v).card) a)
    (Nat.mul_le_mul_left (link F v).card b)
  rw [← Nat.add_mul,Nat.sub_add_cancel bounds.1,Nat.mul_comm B M] at hfin
  exact hfin

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro rel test r hr n k hk hn _
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1 := ⟨k-1,by omega⟩
  have := Nat.le_mul_of_pos_left (s+1) (by omega : 0 < r)
  rw [show n-(s+1)+1=n-s by omega]
  apply f_le_forall
  intro F hF hf
  obtain ⟨G,hc,hu,hfree,hs⟩ := exists_shifted r (s+1) F
    (fun E he => (mem_powersetCard.mp (hF he)).2) hf
  rw [← hc]
  exact compare_hosts rel test n r s hr (by omega) hn G hu hfree (shifted_mem G hs)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2
