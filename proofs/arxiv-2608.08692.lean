import OMAStatements.S_arxiv_2608_08692
open Finset

open OMA.S_arxiv_2608_08692

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def complementWeights (p : Weighted G) : Weighted G where
  partition := p.partition
  weight b := if b ∈ p.partition.1.parts then remaining p b else 0
  bounded b hb := by simp [hb, remaining]
  outside b hb := by simp [hb]

lemma flip_weight (p : Weighted G) (b : Finset (Fin n))
    (hb : b ∈ p.partition.1.parts) : (complementWeights p).weight b = remaining p b := by
  simp [complementWeights, hb]

lemma flip_remaining (p : Weighted G) (b : Finset (Fin n))
    (hb : b ∈ p.partition.1.parts) : remaining (complementWeights p) b = p.weight b := by
  unfold remaining
  rw [flip_weight p b hb]
  exact Nat.sub_sub_self (p.bounded b hb)

lemma weight_ext {p q : Weighted G} (hP : p.partition = q.partition)
    (hw : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases hP
  cases hw
  rfl

lemma complementWeights_involutive (p : Weighted G) : complementWeights (complementWeights p) = p := by
  refine weight_ext (p := complementWeights (complementWeights p)) (q := p) rfl ?_
  funext b
  by_cases hb : b ∈ p.partition.1.parts
  · rw [flip_weight (complementWeights p) b hb, flip_remaining p b hb]
  · exact ((complementWeights (complementWeights p)).outside b hb).trans (p.outside b hb).symm

lemma flip_refines (p q : Weighted G) :
    Refines (complementWeights p) (complementWeights q) ↔ Refines p q := by
  have hw (b : Finset (Fin n)) :
      (∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), (complementWeights p).weight a) =
      ∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), remaining p a := by
    exact sum_congr rfl (fun a ha => flip_weight p a (mem_filter.1 ha).1)
  have hr (b : Finset (Fin n)) :
      (∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), remaining (complementWeights p) a) =
      ∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), p.weight a := by
    exact sum_congr rfl (fun a ha => flip_remaining p a (mem_filter.1 ha).1)
  change (_ ∧ (∀ b ∈ q.partition.1.parts,
      (∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), (complementWeights p).weight a) ≤
        (complementWeights q).weight b ∧
      (∑ a ∈ p.partition.1.parts.filter (fun a => a ⊆ b), remaining (complementWeights p) a) ≤
        remaining (complementWeights q) b)) ↔ _
  simp only [Refines, hw, hr]
  exact and_congr_right fun _ => forall₂_congr fun b hb => by
    rw [flip_weight q b hb, flip_remaining q b hb, and_comm]

def flipEquiv (j k : ℕ) (hj : k = n - 1 - j) (hk : j = n - 1 - k) :
    MaxInterval G j ≃ MaxInterval G k := by
  have maps (i t : ℕ) (eqt : t = n - 1 - i) (eqi : i = n - 1 - t)
      (p : MaxInterval G i) : complementWeights p.1 ∈ {p : Weighted G |
        (∑ b ∈ p.partition.1.parts, p.weight b) ≤ t ∧
        (∑ b ∈ p.partition.1.parts, remaining p b) ≤ n - 1 - t} := by
    change (∑ b ∈ p.1.partition.1.parts, (complementWeights p.1).weight b) ≤ t ∧
      (∑ b ∈ p.1.partition.1.parts, remaining (complementWeights p.1) b) ≤ n - 1 - t
    rw [sum_congr rfl (flip_weight p.1), sum_congr rfl (flip_remaining p.1)]
    exact ⟨eqt.symm ▸ p.2.2, eqi ▸ p.2.1⟩
  exact {
    toFun := fun p => ⟨complementWeights p.1, maps j k hj hk p⟩
    invFun := fun p => ⟨complementWeights p.1, maps k j hk hj p⟩
    left_inv := fun p => Subtype.ext (complementWeights_involutive p.1)
    right_inv := fun p => Subtype.ext (complementWeights_involutive p.1) }

def zeroWeights (p : Bond G) : Weighted G :=
  ⟨p, fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

lemma sum_capacity {s : Finset (Fin n)} (P : Finpartition s) :
    (∑ b ∈ P.parts, (b.card - 1)) + P.parts.card = s.card := by
  calc
    _ = ∑ b ∈ P.parts, ((b.card - 1) + 1) := by simp [sum_add_distrib]
    _ = ∑ b ∈ P.parts, b.card := by
      apply sum_congr rfl
      intro b hb
      exact Nat.sub_add_cancel (card_pos.2
        (nonempty_iff_ne_empty.2 (P.ne_bot hb)))
    _ = _ := P.sum_card_parts

lemma zero_weight (p : MaxInterval G 0) (b : Finset (Fin n)) : p.1.weight b = 0 := by
  by_cases hb : b ∈ p.1.partition.1.parts
  · have hsum := single_le_sum (fun a _ => Nat.zero_le (p.1.weight a)) hb
    exact Nat.eq_zero_of_le_zero (hsum.trans p.2.1)
  · exact p.1.outside b hb

def zeroEquiv (hn : 0 < n) : MaxInterval G 0 ≃ Bond G where
  toFun p := p.1.partition
  invFun p := ⟨zeroWeights p, by
    constructor
    · simp [zeroWeights]
    · have h := sum_capacity p.1
      have hp : p.1.parts.card ≠ 0 := by
        intro hzero
        have hempty := card_eq_zero.1 hzero
        simp [hempty] at h
        omega
      simp only [zeroWeights, remaining, Nat.sub_zero, card_univ, Fintype.card_fin] at *
      omega⟩
  left_inv p := Subtype.ext (weight_ext rfl (funext fun b => (zero_weight p b).symm))
  right_inv _ := rfl

lemma zero_refines (p q : MaxInterval G 0) :
    p.1.partition.1 ≤ q.1.partition.1 ↔ Refines p.1 q.1 := by
  constructor
  · intro h
    refine ⟨h, fun b hb => ?_⟩
    simp only [zero_weight p, zero_weight q, sum_const_zero, le_refl, true_and,
      remaining, Nat.sub_zero]
    let parts := p.1.partition.1.parts.filter (fun a => a ⊆ b)
    have hs : parts.sup id ≤ b := Finset.sup_le (fun a ha => (mem_filter.1 ha).2)
    have hsub : parts ⊆ p.1.partition.1.parts := filter_subset _ _
    let part : Finpartition (parts.sup id) := p.1.partition.1.ofSubset hsub rfl
    change (∑ a ∈ parts, (a.card - 1)) ≤ b.card - 1
    have hcard := sum_capacity part
    change (∑ a ∈ parts, (a.card - 1)) + parts.card = (parts.sup id).card at hcard
    have hle : (parts.sup id).card ≤ b.card := card_le_card hs
    by_cases he : parts.Nonempty
    · have := card_pos.2 he
      omega
    · simp [not_nonempty_iff_eq_empty.1 he]
  · exact fun h => h.1

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08692.main := by
  intro n G hG
  have hn : 0 < n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Fin.pos v
  refine ⟨?_, ?_⟩
  · intro j hj
    refine ⟨flipEquiv j (n - 1 - j) rfl (Nat.sub_sub_self hj).symm, ?_⟩
    exact fun p q => flip_refines p.1 q.1
  · intro j hj
    rcases hj with rfl | rfl
    · exact ⟨zeroEquiv hn, zero_refines⟩
    · let e : MaxInterval G (n - 1) ≃ MaxInterval G 0 :=
        flipEquiv (n - 1) 0 (Nat.sub_self _).symm (Nat.sub_zero _).symm
      refine ⟨e.trans (zeroEquiv hn), fun p q => ?_⟩
      exact (zero_refines (e p) (e q)).trans (flip_refines p.1 q.1)
