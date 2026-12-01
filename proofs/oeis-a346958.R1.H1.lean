import OMAReductions.R_oeis_a346958_R1

-- Original proof, released under Apache-2.0.
-- Upstream target and arithmetic lemmas: reductions/oeis-a346958.R1.lean on main.
-- Upstream reduction credit: @7fff-zip; Apache-2.0.

namespace GridIso
open Finset

def hx (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun p => (p.1 + 1, p.2))
def vy (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun p => (p.1, p.2 + 1))
def box (A : Finset (ℤ × ℤ)) := vy (hx A)

lemma hx_growth (A : Finset (ℤ × ℤ)) :
    A.card + (A.image Prod.snd).card ≤ (hx A).card := by
  have hsub : A ⊆ hx A := Finset.subset_union_left
  have hp : A.image Prod.snd ⊆ ((hx A \ A).image Prod.snd) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have hn : (A.filter (fun q => q.2 = p.2)).Nonempty := ⟨p, by simp [hp]⟩
    obtain ⟨q, hq, hmax⟩ := (A.filter (fun q => q.2 = p.2)).exists_max_image Prod.fst hn
    have hqA := (mem_filter.mp hq).1
    have hqy := (mem_filter.mp hq).2
    refine mem_image.mpr ⟨(q.1+1,q.2), mem_sdiff.mpr ⟨?_, ?_⟩, hqy⟩
    · exact mem_union_right _ (mem_image.mpr ⟨q, hqA, rfl⟩)
    · intro h
      have hh := hmax (q.1+1,q.2) (mem_filter.mpr ⟨h,hqy⟩)
      simp only [Prod.fst] at hh
      omega
  have hc := (card_le_card hp).trans (card_image_le (s := hx A \ A))
  have hd := card_sdiff_add_card_eq_card hsub
  omega

lemma vy_growth (A : Finset (ℤ × ℤ)) :
    A.card + (A.image Prod.fst).card ≤ (vy A).card := by
  have hsub : A ⊆ vy A := Finset.subset_union_left
  have hp : A.image Prod.fst ⊆ ((vy A \ A).image Prod.fst) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hn : (A.filter (fun q => q.1 = p.1)).Nonempty := ⟨p, by simp [hp]⟩
    obtain ⟨q, hq, hmax⟩ := (A.filter (fun q => q.1 = p.1)).exists_max_image Prod.snd hn
    have hqA := (mem_filter.mp hq).1
    have hqx := (mem_filter.mp hq).2
    refine mem_image.mpr ⟨(q.1,q.2+1), mem_sdiff.mpr ⟨?_, ?_⟩, hqx⟩
    · exact mem_union_right _ (mem_image.mpr ⟨q, hqA, rfl⟩)
    · intro h
      have hh := hmax (q.1,q.2+1) (mem_filter.mpr ⟨h,hqx⟩)
      simp only [Prod.snd] at hh
      omega
  have hc := (card_le_card hp).trans (card_image_le (s := vy A \ A))
  have hd := card_sdiff_add_card_eq_card hsub
  omega

lemma hx_proj (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    (A.image Prod.fst).card + 1 ≤ ((hx A).image Prod.fst).card := by
  apply Nat.succ_le_iff.mpr
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · exact image_subset_image Finset.subset_union_left
  · intro heq
    obtain ⟨p,hp,hmax⟩ := A.exists_max_image Prod.fst hA
    have h : p.1+1 ∈ (hx A).image Prod.fst := mem_image.mpr
      ⟨(p.1+1,p.2), mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩), rfl⟩
    rw [← heq] at h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    have hle := hmax q hq
    omega

lemma box_growth (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    A.card + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤ (box A).card := by
  have h1 := hx_growth A
  have h2 := vy_growth (hx A)
  have h3 := hx_proj A hA
  unfold box
  omega

lemma proj_product (A : Finset (ℤ × ℤ)) :
    A.card ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
  rw [← card_product]
  apply card_le_card
  intro p hp
  exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩

end GridIso

namespace GridIso

lemma sqrt_growth (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    (A.card : ℝ) + 2 * Real.sqrt A.card + 1 ≤ (box A).card := by
  have hg : (A.card : ℝ) + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤ (box A).card := by
    exact_mod_cast box_growth A hA
  have hp : (A.card : ℝ) ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
    exact_mod_cast proj_product A
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ A.card by positivity)
  have hr : (0 : ℝ) ≤ (A.image Prod.fst).card := by positivity
  have hc : (0 : ℝ) ≤ (A.image Prod.snd).card := by positivity
  have hs := Real.sqrt_nonneg (A.card : ℝ)
  have hd := sq_nonneg ((A.image Prod.fst).card - (A.image Prod.snd).card : ℝ)
  have hsum : 2 * Real.sqrt A.card ≤ (A.image Prod.fst).card + (A.image Prod.snd).card := by
    nlinarith
  linarith

lemma algebra_balanced (u v b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbal : |u-v| ≤ 1) (hb : 2*u+2*v+2 ≤ b) :
    8*(u^2+v^2)+4*b ≤ b^2+8 := by
  have h1 : 0 ≤ b-2*(u+v)-2 := by linarith
  have h2 : 0 ≤ b+2*(u+v)-2 := by linarith
  have h3 := mul_nonneg h1 h2
  have h4 := (abs_le.mp hbal).1
  have h5 := (abs_le.mp hbal).2
  have h6 := mul_nonneg (show 0 ≤ 1-(u-v) by linarith) (show 0 ≤ 1+(u-v) by linarith)
  nlinarith

lemma algebra_unbalanced (u v b : ℝ) (hv : 0 ≤ v) (huv : v+1 ≤ u)
    (hb : u^2-v^2+2*u+1 ≤ b) :
    8*(u^2+v^2)+4*b ≤ b^2+8 := by
  let w := u+v
  let d := u-v
  have hd : 0 ≤ d-1 := by dsimp [d]; linarith
  have hw : 0 ≤ w-1 := by dsimp [w]; linarith
  have hlast : 0 ≤ d*w+3*d+3*w+5 := by
    have hd' : 0 ≤ d := by linarith
    have hw' : 0 ≤ w := by linarith
    positivity
  have hp := mul_nonneg (mul_nonneg hd hw) hlast
  have hbase : (w+1)*(d+1) = u^2-v^2+2*u+1 := by dsimp [w,d]; ring
  have hf : ((w+1)*(d+1)-2)^2+4-4*(w^2+d^2) =
      (d-1)*(w-1)*(d*w+3*d+3*w+5) := by ring
  have hbase2 : 2 ≤ u^2-v^2+2*u+1 := by
    have hsq := mul_nonneg (show 0 ≤ u-v by linarith) (show 0 ≤ u+v by linarith)
    nlinarith
  have hmon := mul_nonneg (show 0 ≤ b-(u^2-v^2+2*u+1) by linarith)
    (show 0 ≤ b+(u^2-v^2+2*u+1)-4 by linarith)
  rw [← hf] at hp
  rw [hbase] at hp
  dsimp [w,d] at hp
  nlinarith

end GridIso

namespace GridIso

lemma boundary_numerical (a c b₀ b₁ : ℕ) (hne : 0 < a+c)
    (ha : 0 < a → (a : ℝ)+2*Real.sqrt a+1 ≤ c+b₁)
    (hc : 0 < c → (c : ℝ)+2*Real.sqrt c+1 ≤ a+b₀) :
    4 ≤ b₀+b₁ ∧ 8*(a+c)+4*(b₀+b₁) ≤ (b₀+b₁)^2+8 := by
  have hb₀ : (0:ℝ) ≤ b₀ := by positivity
  have hb₁ : (0:ℝ) ≤ b₁ := by positivity
  have hua := Real.sqrt_nonneg (a:ℝ)
  have hvc := Real.sqrt_nonneg (c:ℝ)
  have hsqA := Real.sq_sqrt (show (0:ℝ) ≤ a by positivity)
  have hsqC := Real.sq_sqrt (show (0:ℝ) ≤ c by positivity)
  suffices hh : (4:ℝ) ≤ (b₀:ℝ)+b₁ ∧
      8*((a:ℝ)+c)+4*((b₀:ℝ)+b₁) ≤ ((b₀:ℝ)+b₁)^2+8 by
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  by_cases hza : a=0
  · subst a
    have hcpos : 0<c := by omega
    have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hcpos
    have hvc1 : 1 ≤ Real.sqrt (c:ℝ) := Real.one_le_sqrt.mpr hc1
    have hbound := hc hcpos
    simp only [Nat.cast_zero, zero_add] at hbound
    have hh := algebra_unbalanced (Real.sqrt (c:ℝ)) 0 ((b₀:ℝ)+b₁)
      (by norm_num) (by simpa using hvc1) (by
        nlinarith [hsqC])
    constructor
    · linarith
    · rw [hsqC] at hh
      simpa using hh
  by_cases hzc : c=0
  · subst c
    have hapos : 0<a := by omega
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast hapos
    have hua1 : 1 ≤ Real.sqrt (a:ℝ) := Real.one_le_sqrt.mpr ha1
    have hbound := ha hapos
    simp only [Nat.cast_zero, zero_add] at hbound
    have hh := algebra_unbalanced (Real.sqrt (a:ℝ)) 0 ((b₀:ℝ)+b₁)
      (by norm_num) (by simpa using hua1) (by
        nlinarith [hsqA])
    constructor
    · linarith
    · rw [hsqA] at hh
      simpa using hh
  have ha' := ha (by omega)
  have hc' := hc (by omega)
  have hua1 : 1 ≤ Real.sqrt (a:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤a by omega))
  have hvc1 : 1 ≤ Real.sqrt (c:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤c by omega))
  have hb : 2*Real.sqrt (a:ℝ)+2*Real.sqrt (c:ℝ)+2 ≤ (b₀:ℝ)+b₁ := by linarith
  constructor
  · linarith
  · by_cases hbal : |Real.sqrt (a:ℝ)-Real.sqrt (c:ℝ)| ≤ 1
    · have hh := algebra_balanced (Real.sqrt (a:ℝ)) (Real.sqrt (c:ℝ)) ((b₀:ℝ)+b₁) hua hvc hbal hb
      nlinarith
    · have hsplit : Real.sqrt (c:ℝ)+1 ≤ Real.sqrt (a:ℝ) ∨
          Real.sqrt (a:ℝ)+1 ≤ Real.sqrt (c:ℝ) := by
        rw [abs_le] at hbal
        push_neg at hbal
        rcases lt_or_ge (Real.sqrt (a:ℝ)-Real.sqrt (c:ℝ)) (-1) with hh|hh
        · right; linarith
        · left; have h := hbal hh; linarith
      rcases hsplit with hh|hh
      · have hs := algebra_unbalanced (Real.sqrt (a:ℝ)) (Real.sqrt (c:ℝ)) ((b₀:ℝ)+b₁) hvc hh (by nlinarith)
        nlinarith
      · have hs := algebra_unbalanced (Real.sqrt (c:ℝ)) (Real.sqrt (a:ℝ)) ((b₀:ℝ)+b₁) hua hh (by nlinarith)
        nlinarith

end GridIso

namespace GridIso
open Finset

def embed (e : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1+p.2+e,p.1-p.2)
def coords (e : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := ((p.1+p.2-e)/2,(p.1-p.2-e)/2)
def col (T : Finset (ℤ × ℤ)) (e : ℤ) := T.filter (fun p => (p.1+p.2)%2=e)
def rot (T : Finset (ℤ × ℤ)) (e : ℤ) := (col T e).image (coords e)
def near (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)}
def bd (T : Finset (ℤ × ℤ)) := T.biUnion near \ T

lemma embed_inj (e : ℤ) : Function.Injective (embed e) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [embed] at * <;> omega

lemma embed_coords (e : ℤ) (p : ℤ × ℤ) (h : (p.1+p.2)%2=e) :
    embed e (coords e p) = p := by
  apply Prod.ext <;> dsimp [embed,coords] <;> omega

lemma embed_col (e : ℤ) (p : ℤ × ℤ) :
    ((embed e p).1+(embed e p).2)%2 = e%2 := by
  dsimp [embed]
  omega

lemma embed_rot (T : Finset (ℤ × ℤ)) (e : ℤ) :
    (rot T e).image (embed e) = col T e := by
  unfold rot
  rw [Finset.image_image]
  calc
    (col T e).image (fun p => embed e (coords e p)) = (col T e).image id := by
      apply Finset.image_congr
      intro p hp
      exact embed_coords e p (Finset.mem_filter.mp hp).2
    _ = col T e := Finset.image_id

lemma rot_card (T : Finset (ℤ × ℤ)) (e : ℤ) :
    (rot T e).card = (col T e).card := by
  rw [← embed_rot T e]
  exact (Finset.card_image_of_injective _ (embed_inj e)).symm

lemma col_card_sum (T : Finset (ℤ × ℤ)) :
    (col T 0).card + (col T 1).card = T.card := by
  have h : col T 1 = T.filter (fun p => ¬ (p.1+p.2)%2=0) := by
    unfold col
    apply Finset.filter_congr
    intro p hp
    rcases Int.emod_two_eq (p.1+p.2) with h|h <;> simp [h]
  rw [h]
  exact Finset.card_filter_add_card_filter_not (s := T) _

lemma mem_near (p q : ℤ × ℤ) :
    q ∈ near p ↔ |p.1-q.1|+|p.2-q.2|=1 := by
  simp only [near, mem_insert, mem_singleton, Prod.ext_iff, Prod.fst, Prod.snd]
  rcases le_total 0 (p.1-q.1) with hx|hx <;>
    rcases le_total 0 (p.2-q.2) with hy|hy
  all_goals first | rw [abs_of_nonneg hx,abs_of_nonneg hy] | rw [abs_of_nonneg hx,abs_of_nonpos hy] | rw [abs_of_nonpos hx,abs_of_nonneg hy] | rw [abs_of_nonpos hx,abs_of_nonpos hy]
  all_goals omega

lemma bd_set (T : Finset (ℤ × ℤ)) :
    {q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1-q.1|+|p.2-q.2|=1} = (bd T : Set (ℤ × ℤ)) := by
  ext q
  simp only [Set.mem_setOf_eq, Finset.mem_coe, bd, Finset.mem_sdiff, Finset.mem_biUnion, mem_near]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂,h₁⟩

lemma bd_ncard (T : Finset (ℤ × ℤ)) :
    ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1-q.1|+|p.2-q.2|=1}).ncard = (bd T).card := by
  rw [bd_set,Set.ncard_coe_finset]

lemma neighbor_color (p q : ℤ × ℤ) (h : q ∈ near p) :
    (p.1+p.2)%2 ≠ (q.1+q.2)%2 := by
  simp only [near, mem_insert, mem_singleton] at h
  rcases h with h|h|h|h <;> subst q <;> dsimp <;> omega

lemma near_subset (T : Finset (ℤ × ℤ)) (e : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ T) (q : ℤ × ℤ) (hq : q ∈ near p) (hc : (q.1+q.2)%2=e) :
    q ∈ col T e ∪ col (bd T) e := by
  by_cases h : q ∈ T
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hc⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hq⟩,h⟩,hc⟩

end GridIso

namespace GridIso
open Finset

lemma box_mem_exists (A : Finset (ℤ × ℤ)) (q : ℤ × ℤ) (hq : q ∈ box A) :
    ∃ p ∈ A, (q.1=p.1 ∨ q.1=p.1+1) ∧ (q.2=p.2 ∨ q.2=p.2+1) := by
  rcases Finset.mem_union.mp hq with hq|hq
  · rcases Finset.mem_union.mp hq with hq|hq
    · exact ⟨q,hq,Or.inl rfl,Or.inl rfl⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p,hp,Or.inr rfl,Or.inl rfl⟩
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hr with hr|hr
    · exact ⟨r,hr,Or.inl rfl,Or.inr rfl⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨p,hp,Or.inr rfl,Or.inr rfl⟩

lemma square_neighbor (A : Finset (ℤ × ℤ)) (e : ℤ) (q : ℤ × ℤ)
    (hq : q ∈ box A) : ∃ p ∈ A, embed (e-1) q ∈ near (embed e p) := by
  obtain ⟨p,hp,hx,hy⟩ := box_mem_exists A q hq
  refine ⟨p,hp,?_⟩
  simp only [near, Finset.mem_insert, Finset.mem_singleton, embed, Prod.ext_iff, Prod.fst, Prod.snd]
  omega

lemma box_bound (T : Finset (ℤ × ℤ)) (e : ℤ) (he : e=0 ∨ e=1) :
    (box (rot T e)).card ≤ (col T (1-e)).card + (col (bd T) (1-e)).card := by
  have hsub : (box (rot T e)).image (embed (e-1)) ⊆ col T (1-e) ∪ col (bd T) (1-e) := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p,hp,hn⟩ := square_neighbor (rot T e) e r hr
    have hcenter : embed e p ∈ col T e := by
      rw [← embed_rot T e]
      exact Finset.mem_image_of_mem _ hp
    apply near_subset T (1-e) (embed e p) (Finset.mem_filter.mp hcenter).1 _ hn
    rw [embed_col]
    omega
  calc
    (box (rot T e)).card = ((box (rot T e)).image (embed (e-1))).card :=
      (Finset.card_image_of_injective _ (embed_inj _)).symm
    _ ≤ (col T (1-e) ∪ col (bd T) (1-e)).card := Finset.card_le_card hsub
    _ ≤ (col T (1-e)).card+(col (bd T) (1-e)).card := Finset.card_union_le _ _

lemma isoperimetric (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    4 ≤ ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1-q.1|+|p.2-q.2|=1}).ncard ∧
    8*T.card+4*({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1-q.1|+|p.2-q.2|=1}).ncard ≤
      ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1-q.1|+|p.2-q.2|=1}).ncard^2+8 := by
  let a := (rot T 0).card
  let c := (rot T 1).card
  let b₀ := (col (bd T) 0).card
  let b₁ := (col (bd T) 1).card
  have hac : a+c=T.card := by
    dsimp [a,c]
    rw [rot_card,rot_card,col_card_sum]
  have hbb : b₀+b₁=(bd T).card := col_card_sum (bd T)
  have hg₀ : 0<a → (a:ℝ)+2*Real.sqrt a+1 ≤ c+b₁ := by
    intro ha
    have hg := sqrt_growth (rot T 0) (Finset.card_pos.mp ha)
    have hb := box_bound T 0 (Or.inl rfl)
    norm_num only [sub_zero] at hb
    rw [← rot_card T 1] at hb
    have hb' : ((box (rot T 0)).card:ℝ) ≤ c+b₁ := by exact_mod_cast hb
    exact hg.trans hb'
  have hg₁ : 0<c → (c:ℝ)+2*Real.sqrt c+1 ≤ a+b₀ := by
    intro hc
    have hg := sqrt_growth (rot T 1) (Finset.card_pos.mp hc)
    have hb := box_bound T 1 (Or.inr rfl)
    norm_num only [sub_self] at hb
    rw [← rot_card T 0] at hb
    have hb' : ((box (rot T 1)).card:ℝ) ≤ a+b₀ := by exact_mod_cast hb
    exact hg.trans hb'
  have hh := boundary_numerical a c b₀ b₁ (by rw [hac]; exact hT.card_pos) hg₀ hg₁
  rw [hac,hbb] at hh
  simpa only [bd_ncard] using hh

end GridIso


theorem OMA.solution : OMA.R_oeis_a346958_R1.H1 := by
  intro T hT
  exact GridIso.isoperimetric T hT
