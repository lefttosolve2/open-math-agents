import OMAStatements.S_arxiv_2401_12883
import Mathlib

namespace OMA.D2401
open OMA.S_arxiv_2401_12883 Classical

def PairsAt {n} (G : SimpleGraph (Fin n)) k (u : Fin n) :=
  {p : ProperColoring G k × ProperColoring G k // p.1.1 u < p.2.1 u ∧ ∀ i, i ≠ u → p.1.1 i = p.2.1 i}
noncomputable instance {n} (G : SimpleGraph (Fin n)) k (u : Fin n) : Fintype (PairsAt G k u) := by unfold PairsAt; infer_instance
noncomputable def pairsAt {n} (G : SimpleGraph (Fin n)) k (u : Fin n) := Nat.card (PairsAt G k u)

lemma pairs_eq {n} (G : SimpleGraph (Fin n)) k : pairsCount G k = ∑ u, pairsAt G k u := by
  have adj (c d : ProperColoring G k) : (coloringGraph G k).Adj c d ↔ ∃ u, c.1 u ≠ d.1 u ∧ ∀ i, i ≠ u → c.1 i = d.1 i := by
    show Set.ncard {i : Fin n | c.1 i ≠ d.1 i} = 1 ↔ _
    rw [Set.ncard_eq_one]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, show u ∈ {i | c.1 i ≠ d.1 i} from hu ▸ rfl, fun i hi => by by_contra h; exact hi (show i ∈ ({u} : Set (Fin n)) from hu ▸ h)⟩,
      fun ⟨u, hu, h⟩ => ⟨u, Set.ext fun i => ⟨fun hi => by by_contra h'; exact hi (h i h'), fun h' => h' ▸ hu⟩⟩⟩
  unfold pairsCount pairsAt; rw [← Nat.card_sigma]; apply Nat.card_congr; symm
  refine Equiv.ofBijective (fun q => ⟨s(q.2.1.1, q.2.1.2), (adj ..).2 ⟨q.1, q.2.2.1.ne, q.2.2.2⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨u, ⟨⟨c, d⟩, h1, h2⟩⟩ ⟨u', ⟨⟨c', d'⟩, h1', h2'⟩⟩ he
    have he' := Sym2.eq_iff.1 (congrArg Subtype.val he)
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : u = u' := by by_contra hne; exact h1.ne (h2' u hne)
      rfl
    · obtain rfl : u = u' := by by_contra hne; exact h1.ne (h2' u hne).symm
      exact absurd (h1.trans h1') (lt_irrefl _)
  · rintro ⟨e, he⟩; induction e using Sym2.ind with
    | h c d =>
      obtain ⟨u, hu, h⟩ := (adj ..).1 he
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · exact ⟨⟨u, ⟨(c, d), hlt, h⟩⟩, rfl⟩
      · exact ⟨⟨u, ⟨(d, c), hgt, fun i hi => (h i hi).symm⟩⟩, Subtype.ext Sym2.eq_swap⟩

lemma card_lt {k} (T : Finset (Fin k)) : Nat.card {ab : Fin k × Fin k // ab.1 < ab.2 ∧ ab.1 ∈ T ∧ ab.2 ∈ T} = T.card.choose 2 := by
  rw [← Finset.card_powersetCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun ab _ => ({ab.1, ab.2} : Finset (Fin k)))
    (fun ab hab => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      exact Finset.mem_powersetCard.2 ⟨fun x hx => (Finset.mem_insert.1 hx).elim (· ▸ hab.2.1) fun h => (Finset.mem_singleton.1 h) ▸ hab.2.2, Finset.card_pair hab.1.ne⟩)
    (fun ab hab ab' hab' he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab hab'
      have h1 : ab.1 ∈ ({ab'.1, ab'.2} : Finset (Fin k)) := he ▸ by simp
      have h2 : ab.2 ∈ ({ab'.1, ab'.2} : Finset (Fin k)) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1 ▸ h2 ▸ hab.1) (lt_irrefl _)
      · exact Prod.ext h1 h2
      · exact absurd (hab'.1.trans (h1 ▸ h2 ▸ hab.1)) (lt_irrefl _)
      · exact absurd (h1 ▸ h2 ▸ hab.1) (lt_irrefl _))
    (fun S hS => by
      obtain ⟨hST, hcard⟩ := Finset.mem_powersetCard.1 hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
      have hxT : x ∈ T := hST (Finset.mem_insert_self x {y})
      have hyT : y ∈ T := hST (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(x, y), by simp [h, hxT, hyT], rfl⟩
      · exact ⟨(y, x), by simp [h, hxT, hyT], Finset.pair_comm _ _⟩)

section ext
variable {n : ℕ} (H : SimpleGraph (Fin (n + 1))) (H' : SimpleGraph (Fin n)) (N : Finset (Fin n)) (k : ℕ)
  (hres : ∀ x y : Fin n, H.Adj x.castSucc y.castSucc ↔ H'.Adj x y)
  (hlast : ∀ x : Fin n, H.Adj (Fin.last n) x.castSucc ↔ x ∈ N)
  (hclq : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → H'.Adj x y)

def extC (c : Fin n → Fin k) (a : Fin k) : Fin (n + 1) → Fin k := Fin.lastCases a c

include hres hlast in
lemma extC_p (c : ProperColoring H' k) a (ha : ∀ x ∈ N, c.1 x ≠ a) i j (hij : H.Adj i j) : extC k c.1 a i ≠ extC k c.1 a j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (H.loopless.irrefl _)
    | cast y => simpa [extC] using (ha y ((hlast y).1 hij)).symm
  | cast x =>
    induction j using Fin.lastCases with
    | last => simpa [extC] using ha x ((hlast x).1 hij.symm)
    | cast y => simpa [extC] using c.2 x y ((hres x y).1 hij)

include hres hlast hclq in
lemma chrom_ext : chromCount H k = chromCount H' k * (k - N.card) := by
  unfold chromCount
  have e : ProperColoring H k ≃ Σ c : ProperColoring H' k, {a : Fin k // ∀ x ∈ N, c.1 x ≠ a} :=
    { toFun := fun c => ⟨⟨fun x => c.1 x.castSucc, fun x y h => c.2 _ _ ((hres x y).2 h)⟩, ⟨c.1 (Fin.last n), fun x hx => (c.2 _ _ ((hlast x).2 hx)).symm⟩⟩
      invFun := fun q => ⟨extC k q.1.1 q.2.1, extC_p H H' N k hres hlast q.1 q.2.1 q.2.2⟩
      left_inv := fun _ => Subtype.ext <| funext fun i => by induction i using Fin.lastCases <;> simp [extC]
      right_inv := fun ⟨_, _⟩ => Sigma.subtype_ext (Subtype.ext (funext fun _ => by simp [extC])) (by simp [extC]) }
  have hc (c : ProperColoring H' k) : Nat.card {a : Fin k // ∀ x ∈ N, c.1 x ≠ a} = k - N.card := by
    have hinj : Set.InjOn c.1 N := fun x hx y hy hxy => by by_contra hne; exact c.2 x y (hclq x hx y hy hne) hxy
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun a => ∀ x ∈ N, c.1 x ≠ a) = Finset.univ \ N.image c.1 by ext; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hinj]
  rw [Nat.card_congr e, Nat.card_sigma]; simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

include hres hlast hclq in
lemma pairs_last : pairsAt H k (Fin.last n) = chromCount H' k * (k - N.card).choose 2 := by
  unfold pairsAt chromCount
  have e : PairsAt H k (Fin.last n) ≃ Σ c : ProperColoring H' k,
      {ab : Fin k × Fin k // ab.1 < ab.2 ∧ ab.1 ∈ Finset.univ \ N.image c.1 ∧ ab.2 ∈ Finset.univ \ N.image c.1} :=
    { toFun := fun p => ⟨⟨fun x => p.1.1.1 x.castSucc, fun x y h => p.1.1.2 _ _ ((hres x y).2 h)⟩,
        ⟨(p.1.1.1 (Fin.last n), p.1.2.1 (Fin.last n)), p.2.1,
          by simp; exact fun x hx => (p.1.1.2 _ _ ((hlast x).2 hx)).symm,
          by simp; exact fun x hx => by rw [p.2.2 _ (Fin.castSucc_ne_last x)]; exact (p.1.2.2 _ _ ((hlast x).2 hx)).symm⟩⟩
      invFun := fun q => ⟨(⟨extC k q.1.1 q.2.1.1, extC_p H H' N k hres hlast q.1 q.2.1.1 (by have := q.2.2.2.1; simpa using this)⟩,
          ⟨extC k q.1.1 q.2.1.2, extC_p H H' N k hres hlast q.1 q.2.1.2 (by have := q.2.2.2.2; simpa using this)⟩),
        by simpa [extC] using q.2.2.1, fun i hi => by induction i using Fin.lastCases with | last => exact absurd rfl hi | cast _ => simp [extC]⟩
      left_inv := fun ⟨⟨_, _⟩, _, h2⟩ => Subtype.ext <| Prod.ext
        (Subtype.ext <| funext fun i => by induction i using Fin.lastCases <;> simp [extC])
        (Subtype.ext <| funext fun i => by induction i using Fin.lastCases <;> simp [extC]; exact h2 _ (Fin.castSucc_ne_last _))
      right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => Sigma.subtype_ext (Subtype.ext (funext fun _ => by simp [extC])) (by simp [extC]) }
  have hc (c : ProperColoring H' k) : Nat.card {ab : Fin k × Fin k // ab.1 < ab.2 ∧ ab.1 ∈ Finset.univ \ N.image c.1 ∧ ab.2 ∈ Finset.univ \ N.image c.1} = (k - N.card).choose 2 := by
    have hinj : Set.InjOn c.1 N := fun x hx y hy hxy => by by_contra hne; exact c.2 x y (hclq x hx y hy hne) hxy
    rw [card_lt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hinj]
  rw [Nat.card_congr e, Nat.card_sigma]; simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

include hres hlast hclq in
lemma pairs_cast (u : Fin n) : pairsAt H k u.castSucc = pairsAt H' k u * (k - (N.card + if u ∈ N then 1 else 0)) := by
  unfold pairsAt
  have e : PairsAt H k u.castSucc ≃ Σ p : PairsAt H' k u, {a : Fin k // a ∈ Finset.univ \ (N.image p.1.1.1 ∪ N.image p.1.2.1)} :=
    { toFun := fun p => ⟨⟨(⟨fun x => p.1.1.1 x.castSucc, fun x y h => p.1.1.2 _ _ ((hres x y).2 h)⟩,
          ⟨fun x => p.1.2.1 x.castSucc, fun x y h => p.1.2.2 _ _ ((hres x y).2 h)⟩), p.2.1,
          fun i hi => p.2.2 _ fun h => hi (Fin.castSucc_injective _ h)⟩,
        ⟨p.1.1.1 (Fin.last n), by
          have hag := p.2.2 _ (Fin.castSucc_ne_last u).symm; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, not_or, not_exists, not_and]
          exact ⟨fun x hx => (p.1.1.2 _ _ ((hlast x).2 hx)).symm, fun x hx => by rw [hag]; exact (p.1.2.2 _ _ ((hlast x).2 hx)).symm⟩⟩⟩
      invFun := fun q => ⟨(⟨extC k q.1.1.1.1 q.2.1, extC_p H H' N k hres hlast q.1.1.1 q.2.1 (by have hq := (Finset.mem_sdiff.1 q.2.2).2; simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hq; exact hq.1)⟩,
          ⟨extC k q.1.1.2.1 q.2.1, extC_p H H' N k hres hlast q.1.1.2 q.2.1 (by have hq := (Finset.mem_sdiff.1 q.2.2).2; simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hq; exact hq.2)⟩),
        by simpa [extC] using q.1.2.1, fun i hi => by
          induction i using Fin.lastCases with | last => simp [extC] | cast x => simpa [extC] using q.1.2.2 x fun h => hi (h ▸ rfl)⟩
      left_inv := fun ⟨⟨_, _⟩, _, h2⟩ => Subtype.ext <| Prod.ext
        (Subtype.ext <| funext fun i => by induction i using Fin.lastCases <;> simp [extC])
        (Subtype.ext <| funext fun i => by induction i using Fin.lastCases <;> simp [extC]; exact h2 _ (Fin.castSucc_ne_last u).symm)
      right_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, _, _⟩ => Sigma.subtype_ext (Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => by simp [extC])) (Subtype.ext (funext fun _ => by simp [extC])))) (by simp [extC]) }
  have hc (p : PairsAt H' k u) : (Finset.univ \ (N.image p.1.1.1 ∪ N.image p.1.2.1)).card = k - (N.card + if u ∈ N then 1 else 0) := by
    rcases p with ⟨⟨c, d⟩, h1, h2⟩
    have hinj : Set.InjOn c.1 N := fun x hx y hy hxy => by by_contra hne; exact c.2 x y (hclq x hx y hy hne) hxy
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; congr 1
    by_cases hu : u ∈ N
    · have hT : N.image c.1 ∪ N.image d.1 = insert (d.1 u) (N.image c.1) := by
        ext a; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert]
        exact ⟨fun h => h.elim (fun ⟨x, hx, he⟩ => .inr ⟨x, hx, he⟩) fun ⟨x, hx, he⟩ => by
            by_cases hxu : x = u
            · subst hxu; exact .inl he.symm
            · exact .inr ⟨x, hx, he ▸ h2 x hxu⟩,
          fun h => h.elim (fun he => .inr ⟨u, hu, he.symm⟩) fun ⟨x, hx, he⟩ => .inl ⟨x, hx, he⟩⟩
      have hnot : d.1 u ∉ N.image c.1 := by
        simp only [Finset.mem_image, not_exists, not_and]; intro x hx hcx
        by_cases hxu : x = u
        · subst hxu; exact h1.ne hcx
        · rw [h2 x hxu] at hcx; exact d.2 x u (hclq x hx u hu hxu) hcx
      rw [hT, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, if_pos hu]
    · rw [Finset.image_congr fun x hx => (h2 x fun h => hu (h ▸ hx)).symm, Finset.union_self, Finset.card_image_of_injOn hinj, if_neg hu, add_zero]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
end ext

def Gr (Ns : ℕ → Finset ℕ) i : SimpleGraph (Fin i) := SimpleGraph.fromRel fun x y => x.1 ∈ Ns y.1
def Nf (Ns : ℕ → Finset ℕ) i : Finset (Fin i) := Finset.univ.filter fun x => x.1 ∈ Ns i

def cCl (Ns : ℕ → Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 | i + 1, k => cCl Ns i k * (k - (Ns i).card)
def pCl (Ns : ℕ → Finset ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | i + 1, u, k => if u = i then cCl Ns i k * (k - (Ns i).card).choose 2 else pCl Ns i u k * (k - ((Ns i).card + if u ∈ Ns i then 1 else 0))

section cl
variable (Ns : ℕ → Finset ℕ) (L : ℕ) (hwf : ∀ j < L, ∀ m ∈ Ns j, m < j) (hcl : ∀ j < L, ∀ a ∈ Ns j, ∀ b ∈ Ns j, a < b → a ∈ Ns b)

lemma gr_res i (x y : Fin i) : (Gr Ns (i + 1)).Adj x.castSucc y.castSucc ↔ (Gr Ns i).Adj x y := by simp [Gr, SimpleGraph.fromRel_adj, Fin.castSucc_inj]
include hwf in
lemma gr_last {i} (hi : i < L) (x : Fin i) : (Gr Ns (i + 1)).Adj (Fin.last i) x.castSucc ↔ x ∈ Nf Ns i := by
  simp only [Gr, SimpleGraph.fromRel_adj, Nf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Fin.coe_castSucc]
  exact ⟨fun ⟨_, h⟩ => h.elim (fun h => by have := hwf x.1 (by omega) i h; omega) id, fun h => ⟨(Fin.castSucc_lt_last x).ne', .inr h⟩⟩
include hcl in
lemma gr_clq {i} (hi : i < L) x (hx : x ∈ Nf Ns i) y (hy : y ∈ Nf Ns i) (hxy : x ≠ y) : (Gr Ns i).Adj x y := by
  simp only [Nf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; simp only [Gr, SimpleGraph.fromRel_adj]
  exact ⟨hxy, (lt_or_gt_of_ne (Fin.val_ne_of_ne hxy)).elim (fun h => .inl (hcl i hi _ hx _ hy h)) fun h => .inr (hcl i hi _ hy _ hx h)⟩
include hwf in
lemma card_Nf {i} (hi : i < L) : (Nf Ns i).card = (Ns i).card := by
  have : (Nf Ns i).map Fin.valEmbedding = Ns i := by
    ext m; simp only [Finset.mem_map, Nf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun hm => ⟨⟨m, hwf i hi m hm⟩, hm, rfl⟩⟩
  rw [← this, Finset.card_map]

include hwf hcl in
lemma chrom_cl k : ∀ i ≤ L, chromCount (Gr Ns i) k = cCl Ns i k
  | 0, _ => (Nat.card_eq_one_iff_exists.2 ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun _ => Subtype.ext (funext fun i => i.elim0)⟩)
  | i + 1, hi => by
    rw [chrom_ext _ (Gr Ns i) (Nf Ns i) k (gr_res Ns i) (gr_last Ns L hwf hi) (gr_clq Ns L hcl hi),
      chrom_cl k i (by omega), card_Nf Ns L hwf hi]; rfl

include hwf hcl in
lemma pairs_cl k : ∀ i ≤ L, ∀ u : Fin i, pairsAt (Gr Ns i) k u = pCl Ns i u.1 k
  | 0, _, u => u.elim0
  | i + 1, hi, u => by
    induction u using Fin.lastCases with
    | last =>
      rw [pairs_last _ (Gr Ns i) (Nf Ns i) k (gr_res Ns i) (gr_last Ns L hwf hi) (gr_clq Ns L hcl hi),
        chrom_cl Ns L hwf hcl k i (by omega), card_Nf Ns L hwf hi]; simp [pCl]
    | cast u =>
      rw [pairs_cast _ (Gr Ns i) (Nf Ns i) k (gr_res Ns i) (gr_last Ns L hwf hi) (gr_clq Ns L hcl hi),
        pairs_cl k i (by omega) u, card_Nf Ns L hwf hi]; simp [pCl, u.2.ne, Nf]

include hwf hcl in
lemma pairs_sum k : pairsCount (Gr Ns L) k = ∑ u ∈ Finset.range L, pCl Ns L u k := by
  rw [pairs_eq, Finset.sum_congr rfl fun u _ => pairs_cl Ns L hwf hcl k L le_rfl u]
  exact Fin.sum_univ_eq_sum_range (fun u => pCl Ns L u k) L
end cl

def NsA : ℕ → Finset ℕ | 1 => {0} | 2 => {0, 1} | 3 => {0, 1, 2} | 4 => {0, 1} | 5 => {0} | 6 => {1} | _ => ∅
def NsB : ℕ → Finset ℕ | 1 => {0} | 2 => {0, 1} | 3 => {0, 1} | 5 => {4} | 6 => {4, 5} | 7 => {4, 5} | _ => ∅

end OMA.D2401

open OMA.D2401 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_12883.main) := fun h => by
  have wfA : ∀ j < 8, ∀ m ∈ NsA j, m < j := by decide
  have wfB : ∀ j < 8, ∀ m ∈ NsB j, m < j := by decide
  have clA : ∀ j < 8, ∀ a ∈ NsA j, ∀ b ∈ NsA j, a < b → a ∈ NsA b := by decide
  have clB : ∀ j < 8, ∀ a ∈ NsB j, ∀ b ∈ NsB j, a < b → a ∈ NsB b := by decide
  have h3 := h 8 8 (Gr NsA 8) (Gr NsB 8) (fun k => by
    rw [pairs_sum _ 8 wfA clA, pairs_sum _ 8 wfB clB]
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      simp [Finset.sum_range_succ, pCl, cCl, NsA, NsB, show m + 4 - 1 = m + 3 by omega,
        show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      apply Nat.cast_injective (R := ℚ); push_cast [Nat.cast_choose_two]; ring) 3
  rw [chrom_cl _ 8 wfA clA 3 8 le_rfl, chrom_cl _ 8 wfB clB 3 8 le_rfl] at h3
  exact absurd h3 (by decide)
