import OMAStatements.S_arxiv_2608_22308
import Mathlib

-- Credit: @xor2k
-- Proof of Theorem 5.1 (spanning tree of optimal hyperassignments), arXiv:2608.22308.

open scoped BigOperators
open OMA.S_arxiv_2608_22308

namespace OMA.P_arxiv_2608_22308

abbrev Bipartite (n m : ℕ) := Fin (n + 1) ⊕ Fin m

private def bipGraph {n m : ℕ} (E : Fin (n + 1) → Fin m → Prop) : SimpleGraph (Bipartite n m) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => E a b
    | Sum.inr b, Sum.inl a => E a b
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private def side {n m : ℕ} : Bipartite n m → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private lemma bipGraph_adj_side {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    {u v : Bipartite n m} (h : (bipGraph E).Adj u v) : side u ≠ side v := by
  cases u <;> cases v <;> simp [side, bipGraph] at h ⊢

private lemma walk_length_parity {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    {u v : Bipartite n m} (p : (bipGraph E).Walk u v) :
    (side u = side v ↔ Even p.length) := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hs := bipGraph_adj_side h
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    cases hx : side x <;> cases hy : side y <;> cases hz : side z <;>
      simp_all

private lemma walk_getVert_side {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    {u v : Bipartite n m} (p : (bipGraph E).Walk u v) :
    ∀ t : ℕ, t ≤ p.length →
      (Even t → side (p.getVert t) = side u) ∧
      (Odd t → side (p.getVert t) = !(side u)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun _ => by simp, fun h => absurd h (by decide)⟩
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hadj : (bipGraph E).Adj (p.getVert t) (p.getVert (t + 1)) :=
      p.adj_getVert_succ (by omega)
    have hne := bipGraph_adj_side hadj
    constructor
    · intro hev
      have hodd : Odd t := by
        rcases hev with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hs := hprev.2 hodd
      cases h1 : side (p.getVert (t + 1)) <;> cases h2 : side u <;> simp_all
    · intro hodd
      have hev : Even t := by
        rcases hodd with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      have hs := hprev.1 hev
      cases h1 : side (p.getVert (t + 1)) <;> cases h2 : side u <;> simp_all

private def edgeWeight {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ) :
    Bipartite n m → Bipartite n m → ℝ
  | Sum.inl a, Sum.inr b => W a b
  | Sum.inr b, Sum.inl a => W a b
  | _, _ => 0

private lemma edgeWeight_symm {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (u v : Bipartite n m) : edgeWeight W u v = edgeWeight W v u := by
  cases u <;> cases v <;> rfl

private def altSum {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    (W : Matrix (Fin (n + 1)) (Fin m) ℝ) :
    ∀ {u v : Bipartite n m}, (bipGraph E).Walk u v → ℝ
  | _, _, SimpleGraph.Walk.nil => 0
  | u, _, SimpleGraph.Walk.cons (v := w) _ p => edgeWeight W u w - altSum W p

private def TransPoly {n m : ℕ} (β : Fin m → ℕ) : Set (Fin (n + 1) → Fin m → ℝ) :=
  {x | (∀ a b, 0 ≤ x a b) ∧ (∀ a, (∑ b : Fin m, x a b) = 1) ∧
    (∀ b, (∑ a : Fin (n + 1), x a b) = (β b : ℝ) + 1 / (m : ℝ))}

private def transCost {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (x : Fin (n + 1) → Fin m → ℝ) : ℝ :=
  ∑ a : Fin (n + 1), ∑ b : Fin m, W a b * x a b

private lemma transPoly_nonempty {n m : ℕ} (hm : 0 < m) (β : Fin m → ℕ)
    (hsum : (∑ b : Fin m, β b) = n) : (TransPoly (n := n) β).Nonempty := by
  let x₀ : Fin (n + 1) → Fin m → ℝ :=
    fun _ b => ((β b : ℝ) + 1 / (m : ℝ)) / ((n : ℝ) + 1)
  refine ⟨x₀, ?_, ?_, ?_⟩
  · intro a b
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  · intro a
    simp only [x₀, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumR : (∑ b : Fin m, (β b : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hsumR]
    field_simp
  · intro b
    simp only [x₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast, mul_div_cancel₀ _ hn1]

private lemma transPoly_compact {n m : ℕ} (β : Fin m → ℕ) :
    IsCompact (TransPoly (n := n) β) := by
  let box : Set (Fin (n + 1) → Fin m → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : TransPoly (n := n) β ⊆ box := by
    intro x hx a _ b _
    refine ⟨hx.1 a b, ?_⟩
    have hle : x a b ≤ ∑ b' : Fin m, x a b' :=
      Finset.single_le_sum (fun b' _ => hx.1 a b') (Finset.mem_univ b)
    linarith [hx.2.1 a]
  have hclosed : IsClosed (TransPoly (n := n) β) := by
    have h1 : IsClosed {x : Fin (n + 1) → Fin m → ℝ | ∀ a b, 0 ≤ x a b} := by
      have : {x : Fin (n + 1) → Fin m → ℝ | ∀ a b, 0 ≤ x a b} =
          ⋂ a, ⋂ b, {x | 0 ≤ x a b} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le continuous_const ((continuous_apply b).comp (continuous_apply a))
    have h2 : IsClosed {x : Fin (n + 1) → Fin m → ℝ | ∀ a, (∑ b : Fin m, x a b) = 1} := by
      have : {x : Fin (n + 1) → Fin m → ℝ | ∀ a, (∑ b : Fin m, x a b) = 1} =
          ⋂ a, {x | (∑ b : Fin m, x a b) = 1} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun a =>
        isClosed_eq (continuous_finset_sum _ fun b _ => (continuous_apply b).comp (continuous_apply a))
          continuous_const
    have h3 : IsClosed {x : Fin (n + 1) → Fin m → ℝ |
        ∀ b, (∑ a : Fin (n + 1), x a b) = (β b : ℝ) + 1 / (m : ℝ)} := by
      have : {x : Fin (n + 1) → Fin m → ℝ |
          ∀ b, (∑ a : Fin (n + 1), x a b) = (β b : ℝ) + 1 / (m : ℝ)} =
          ⋂ b, {x | (∑ a : Fin (n + 1), x a b) = (β b : ℝ) + 1 / (m : ℝ)} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun b =>
        isClosed_eq (continuous_finset_sum _ fun a _ => (continuous_apply b).comp (continuous_apply a))
          continuous_const
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma transCost_continuous {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ) :
    Continuous (transCost W) := by
  unfold transCost
  exact continuous_finset_sum _ fun a _ =>
    continuous_finset_sum _ fun b _ =>
      continuous_const.mul ((continuous_apply b).comp (continuous_apply a))

private lemma cycle_ineq {n m : ℕ} {W : Matrix (Fin (n + 1)) (Fin m) ℝ} {β : Fin m → ℕ}
    {x : Fin (n + 1) → Fin m → ℝ}
    (hxP : x ∈ TransPoly (n := n) β) (hmin : IsMinOn (transCost W) (TransPoly (n := n) β) x)
    (hgen : GenericWeights W)
    {k : ℕ} (hk : 2 ≤ k) (a : Fin k ↪ Fin (n + 1)) (b : Fin k ↪ Fin m)
    (hpos : ∀ i : Fin k, 0 < x (a (cyclicSuccessor i)) (b i)) :
    (∑ i : Fin k, W (a (cyclicSuccessor i)) (b i)) < ∑ i : Fin k, W (a i) (b i) := by
  classical
  have hk0 : 0 < k := by omega
  haveI : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hsucc_inj : Function.Injective (cyclicSuccessor (k := k)) := by
    intro i j heq
    have hval := congr_arg Fin.val heq
    simp only [cyclicSuccessor] at hval
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
      ext; omega
    · have hj' : j.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval
      omega
    · have hi' : i.val + 1 = k := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval
      omega
    · ext; omega
  have hsucc_bij : Function.Bijective (cyclicSuccessor (k := k)) :=
    (Finite.injective_iff_bijective).mp hsucc_inj
  let vals : Finset ℝ := Finset.univ.image fun i : Fin k => x (a (cyclicSuccessor i)) (b i)
  have hvals_ne : vals.Nonempty := Finset.univ_nonempty.image _
  let δ : ℝ := vals.min' hvals_ne
  have hδ_pos : 0 < δ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    change 0 < vals.min' hvals_ne
    rw [← hi]
    exact hpos i
  have hδ_le : ∀ i : Fin k, δ ≤ x (a (cyclicSuccessor i)) (b i) := fun i =>
    Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let Δ : Fin (n + 1) → Fin m → ℝ := fun r c =>
    (∑ i : Fin k, if r = a i ∧ c = b i then δ else 0) -
    (∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0)
  let x' : Fin (n + 1) → Fin m → ℝ := fun r c => x r c + Δ r c
  have hx'P : x' ∈ TransPoly (n := n) β := by
    refine ⟨?_, ?_, ?_⟩
    · intro r c
      have hplus : 0 ≤ ∑ i : Fin k, if r = a i ∧ c = b i then δ else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> linarith
      by_cases hex : ∃ i : Fin k, r = a (cyclicSuccessor i) ∧ c = b i
      · rcases hex with ⟨i₀, hr, hc⟩
        have hminus : (∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) = δ := by
          rw [Finset.sum_eq_single i₀]
          · simp [hr, hc]
          · intro i _ hine
            have : ¬ (r = a (cyclicSuccessor i) ∧ c = b i) := by
              rintro ⟨_, hc'⟩
              exact hine (b.injective (hc'.symm.trans hc))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hle := hδ_le i₀
        rw [← hr, ← hc] at hle
        change 0 ≤ x r c + ((∑ i : Fin k, if r = a i ∧ c = b i then δ else 0) -
          (∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0))
        linarith
      · have hminus : (∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have : ¬ (r = a (cyclicSuccessor i) ∧ c = b i) := fun h => hex ⟨i, h⟩
          simp [this]
        have hx0 := hxP.1 r c
        change 0 ≤ x r c + ((∑ i : Fin k, if r = a i ∧ c = b i then δ else 0) -
          (∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0))
        linarith
    · intro r
      have hΔr : (∑ c : Fin m, Δ r c) = 0 := by
        simp only [Δ, Finset.sum_sub_distrib]
        have hS1 : (∑ c : Fin m, ∑ i : Fin k, if r = a i ∧ c = b i then δ else 0) =
            ∑ i : Fin k, ∑ c : Fin m, if r = a i ∧ c = b i then δ else 0 := Finset.sum_comm
        have hS2 : (∑ c : Fin m, ∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) =
            ∑ i : Fin k, ∑ c : Fin m, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0 := Finset.sum_comm
        rw [hS1, hS2]
        have h1 : ∀ i : Fin k, (∑ c : Fin m, if r = a i ∧ c = b i then δ else 0) =
            if r = a i then δ else 0 := by
          intro i
          rw [Finset.sum_eq_single (b i)]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∀ i : Fin k, (∑ c : Fin m, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) =
            if r = a (cyclicSuccessor i) then δ else 0 := by
          intro i
          rw [Finset.sum_eq_single (b i)]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1, h2]
        have heq := Equiv.sum_comp (Equiv.ofBijective _ hsucc_bij) (fun j : Fin k => if r = a j then δ else 0)
        simp only [Equiv.ofBijective_apply] at heq
        linarith
      simp only [x', Finset.sum_add_distrib, hΔr, add_zero, hxP.2.1 r]
    · intro c
      have hΔc : (∑ r : Fin (n + 1), Δ r c) = 0 := by
        simp only [Δ, Finset.sum_sub_distrib]
        have hS1 : (∑ r : Fin (n + 1), ∑ i : Fin k, if r = a i ∧ c = b i then δ else 0) =
            ∑ i : Fin k, ∑ r : Fin (n + 1), if r = a i ∧ c = b i then δ else 0 := Finset.sum_comm
        have hS2 : (∑ r : Fin (n + 1), ∑ i : Fin k, if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) =
            ∑ i : Fin k, ∑ r : Fin (n + 1), if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0 := Finset.sum_comm
        rw [hS1, hS2]
        have h1 : ∀ i : Fin k, (∑ r : Fin (n + 1), if r = a i ∧ c = b i then δ else 0) =
            if c = b i then δ else 0 := by
          intro i
          rw [Finset.sum_eq_single (a i)]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∀ i : Fin k, (∑ r : Fin (n + 1), if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0) =
            if c = b i then δ else 0 := by
          intro i
          rw [Finset.sum_eq_single (a (cyclicSuccessor i))]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1, h2]
        ring
      simp only [x', Finset.sum_add_distrib, hΔc, add_zero, hxP.2.2 c]
  have hcost_le : transCost W x ≤ transCost W x' := hmin hx'P
  have hdiff : transCost W x' - transCost W x =
      δ * ((∑ i : Fin k, W (a i) (b i)) - ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i)) := by
    have h1 : transCost W x' - transCost W x = ∑ r : Fin (n + 1), ∑ c : Fin m, W r c * Δ r c := by
      simp only [transCost, x', mul_add, Finset.sum_add_distrib]
      ring
    rw [h1]
    have h2 : ∑ r : Fin (n + 1), ∑ c : Fin m, W r c * Δ r c =
        (∑ r : Fin (n + 1), ∑ c : Fin m, ∑ i : Fin k,
          W r c * (if r = a i ∧ c = b i then δ else 0)) -
        (∑ r : Fin (n + 1), ∑ c : Fin m, ∑ i : Fin k,
          W r c * (if r = a (cyclicSuccessor i) ∧ c = b i then δ else 0)) := by
      simp only [Δ, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h2]
    have hsum_single : ∀ (f : Fin k → Fin (n + 1)),
        (∑ r : Fin (n + 1), ∑ c : Fin m, ∑ i : Fin k,
          W r c * (if r = f i ∧ c = b i then δ else 0)) =
        δ * ∑ i : Fin k, W (f i) (b i) := by
      intro f
      calc ∑ r : Fin (n + 1), ∑ c : Fin m, ∑ i : Fin k,
              W r c * (if r = f i ∧ c = b i then δ else 0)
          = ∑ r : Fin (n + 1), ∑ i : Fin k, ∑ c : Fin m,
              W r c * (if r = f i ∧ c = b i then δ else 0) := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ i : Fin k, ∑ r : Fin (n + 1), ∑ c : Fin m,
              W r c * (if r = f i ∧ c = b i then δ else 0) := Finset.sum_comm
        _ = ∑ i : Fin k, δ * W (f i) (b i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (f i)]
              · rw [Finset.sum_eq_single (b i)]
                · simp [mul_comm]
                · intro c _ hc; simp [hc]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro r _ hr
                refine Finset.sum_eq_zero fun c _ => ?_
                simp [hr]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = δ * ∑ i : Fin k, W (f i) (b i) := by rw [Finset.mul_sum]
    rw [hsum_single a, hsum_single (fun i => a (cyclicSuccessor i))]
    ring
  have hle : ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i) ≤ ∑ i : Fin k, W (a i) (b i) := by
    have hprod : 0 ≤ δ * ((∑ i : Fin k, W (a i) (b i)) - ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i)) := by
      linarith
    have hnonneg : 0 ≤ (∑ i : Fin k, W (a i) (b i)) - ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i) :=
      nonneg_of_mul_nonneg_right hprod hδ_pos
    linarith
  have hne := hgen k hk a b
  exact lt_of_le_of_ne hle (Ne.symm hne)

private lemma cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) {s t : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ p.length)
    (ht1 : 1 ≤ t) (ht2 : t ≤ p.length) (heq : p.getVert s = p.getVert t) : s = t := by
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hget : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ p.length),
      p.support.tail[r - 1]'(by rw [hlen]; omega) = p.getVert r := by
    intro r hr1 hr2
    rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
    congr 1
    omega
  have h1 := hget s hs1 hs2
  have h2 := hget t ht1 ht2
  have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨s - 1, by omega⟩) (a₂ := ⟨t - 1, by omega⟩) (by simpa [h1, h2] using heq)
  have hval := congr_arg Fin.val hinj
  dsimp at hval
  omega

private lemma bip_cycle_extract {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    {u : Bipartite n m} {p : (bipGraph E).Walk u u} (hp : p.IsCycle) :
    ∃ (k : ℕ), 2 ≤ k ∧ ∃ (a : Fin k ↪ Fin (n + 1)) (b : Fin k ↪ Fin m),
      (∀ i : Fin k, E (a i) (b i)) ∧ (∀ i : Fin k, E (a (cyclicSuccessor i)) (b i)) := by
  classical
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have heven : Even p.length := (walk_length_parity p).mp rfl
  rcases heven with ⟨k, hk_eq⟩
  have hklen : p.length = 2 * k := by omega
  have hk2 : 2 ≤ k := by omega
  cases hu : u with
  | inl a₀ =>
    subst hu
    have hside_ev : ∀ i : Fin k, ∃ x : Fin (n + 1), p.getVert (2 * i.val) = Sum.inl x := by
      intro i
      have hs := (walk_getVert_side p (2 * i.val) (by omega)).1 ⟨i.val, by omega⟩
      cases hv : p.getVert (2 * i.val) with
      | inl x => exact ⟨x, rfl⟩
      | inr y => simp [hv, side] at hs
    have hside_odd : ∀ i : Fin k, ∃ y : Fin m, p.getVert (2 * i.val + 1) = Sum.inr y := by
      intro i
      have hs := (walk_getVert_side p (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
      cases hv : p.getVert (2 * i.val + 1) with
      | inl x => simp [hv, side] at hs
      | inr y => exact ⟨y, rfl⟩
    let aFun : Fin k → Fin (n + 1) := fun i => Classical.choose (hside_ev i)
    let bFun : Fin k → Fin m := fun i => Classical.choose (hside_odd i)
    have ha_eq : ∀ i : Fin k, p.getVert (2 * i.val) = Sum.inl (aFun i) :=
      fun i => Classical.choose_spec (hside_ev i)
    have hb_eq : ∀ i : Fin k, p.getVert (2 * i.val + 1) = Sum.inr (bFun i) :=
      fun i => Classical.choose_spec (hside_odd i)
    have ha_inj : Function.Injective aFun := by
      intro i j hij
      let si : ℕ := if i.val = 0 then 2 * k else 2 * i.val
      let sj : ℕ := if j.val = 0 then 2 * k else 2 * j.val
      have hgi : p.getVert si = Sum.inl (aFun i) := by
        by_cases hi0 : i.val = 0
        · simp only [si, hi0, ↓reduceIte, ← hklen, SimpleGraph.Walk.getVert_length]
          have := ha_eq i
          simp only [hi0, mul_zero, SimpleGraph.Walk.getVert_zero] at this
          exact this
        · simp only [si, hi0, ↓reduceIte]; exact ha_eq i
      have hgj : p.getVert sj = Sum.inl (aFun j) := by
        by_cases hj0 : j.val = 0
        · simp only [sj, hj0, ↓reduceIte, ← hklen, SimpleGraph.Walk.getVert_length]
          have := ha_eq j
          simp only [hj0, mul_zero, SimpleGraph.Walk.getVert_zero] at this
          exact this
        · simp only [sj, hj0, ↓reduceIte]; exact ha_eq j
      have hseq := cycle_getVert_inj hp (s := si) (t := sj) (by simp only [si]; split_ifs <;> omega)
        (by simp only [si]; split_ifs <;> omega) (by simp only [sj]; split_ifs <;> omega)
        (by simp only [sj]; split_ifs <;> omega) (by rw [hgi, hgj, hij])
      simp only [si, sj] at hseq
      split_ifs at hseq with hi0 hj0 hj0
      · ext; omega
      · omega
      · omega
      · ext; omega
    have hb_inj : Function.Injective bFun := by
      intro i j hij
      have hseq := cycle_getVert_inj hp (s := 2 * i.val + 1) (t := 2 * j.val + 1)
        (by omega) (by omega) (by omega) (by omega) (by rw [hb_eq i, hb_eq j, hij])
      ext; omega
    refine ⟨k, hk2, ⟨aFun, ha_inj⟩, ⟨bFun, hb_inj⟩, ?_, ?_⟩
    · intro i
      have hadj := p.adj_getVert_succ (i := 2 * i.val) (by omega)
      rw [ha_eq i, hb_eq i] at hadj
      exact hadj
    · intro i
      have hadj := p.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
      rw [hb_eq i] at hadj
      have hnext : p.getVert (2 * i.val + 1 + 1) = Sum.inl (aFun (cyclicSuccessor i)) := by
        by_cases hlt : i.val + 1 < k
        · have hcs : (cyclicSuccessor i).val = i.val + 1 := by
            simp [cyclicSuccessor, Nat.mod_eq_of_lt hlt]
          have hidx : 2 * i.val + 1 + 1 = 2 * (cyclicSuccessor i).val := by omega
          rw [hidx, ha_eq]
        · have hik : i.val + 1 = k := by omega
          have hcs : (cyclicSuccessor i).val = 0 := by
            simp [cyclicSuccessor, hik]
          have hidx : 2 * i.val + 1 + 1 = p.length := by omega
          rw [hidx, SimpleGraph.Walk.getVert_length]
          have h0 := ha_eq (cyclicSuccessor i)
          simp only [hcs, mul_zero, SimpleGraph.Walk.getVert_zero] at h0
          exact h0
      rw [hnext] at hadj
      exact hadj
  | inr b₀ =>
    subst hu
    have hside_ev : ∀ i : Fin k, ∃ y : Fin m, p.getVert (2 * i.val) = Sum.inr y := by
      intro i
      have hs := (walk_getVert_side p (2 * i.val) (by omega)).1 ⟨i.val, by omega⟩
      cases hv : p.getVert (2 * i.val) with
      | inr y => exact ⟨y, rfl⟩
      | inl x => simp [hv, side] at hs
    have hside_odd : ∀ i : Fin k, ∃ x : Fin (n + 1), p.getVert (2 * i.val + 1) = Sum.inl x := by
      intro i
      have hs := (walk_getVert_side p (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
      cases hv : p.getVert (2 * i.val + 1) with
      | inl x => exact ⟨x, rfl⟩
      | inr y => simp [hv, side] at hs
    let bFun : Fin k → Fin m := fun i => Classical.choose (hside_ev i)
    let aFun : Fin k → Fin (n + 1) := fun i => Classical.choose (hside_odd i)
    have hb_eq : ∀ i : Fin k, p.getVert (2 * i.val) = Sum.inr (bFun i) :=
      fun i => Classical.choose_spec (hside_ev i)
    have ha_eq : ∀ i : Fin k, p.getVert (2 * i.val + 1) = Sum.inl (aFun i) :=
      fun i => Classical.choose_spec (hside_odd i)
    have hb_inj : Function.Injective bFun := by
      intro i j hij
      let si : ℕ := if i.val = 0 then 2 * k else 2 * i.val
      let sj : ℕ := if j.val = 0 then 2 * k else 2 * j.val
      have hgi : p.getVert si = Sum.inr (bFun i) := by
        by_cases hi0 : i.val = 0
        · simp only [si, hi0, ↓reduceIte, ← hklen, SimpleGraph.Walk.getVert_length]
          have := hb_eq i
          simp only [hi0, mul_zero, SimpleGraph.Walk.getVert_zero] at this
          exact this
        · simp only [si, hi0, ↓reduceIte]; exact hb_eq i
      have hgj : p.getVert sj = Sum.inr (bFun j) := by
        by_cases hj0 : j.val = 0
        · simp only [sj, hj0, ↓reduceIte, ← hklen, SimpleGraph.Walk.getVert_length]
          have := hb_eq j
          simp only [hj0, mul_zero, SimpleGraph.Walk.getVert_zero] at this
          exact this
        · simp only [sj, hj0, ↓reduceIte]; exact hb_eq j
      have hseq := cycle_getVert_inj hp (s := si) (t := sj) (by simp only [si]; split_ifs <;> omega)
        (by simp only [si]; split_ifs <;> omega) (by simp only [sj]; split_ifs <;> omega)
        (by simp only [sj]; split_ifs <;> omega) (by rw [hgi, hgj, hij])
      simp only [si, sj] at hseq
      split_ifs at hseq with hi0 hj0 hj0
      · ext; omega
      · omega
      · omega
      · ext; omega
    have ha_inj : Function.Injective aFun := by
      intro i j hij
      have hseq := cycle_getVert_inj hp (s := 2 * i.val + 1) (t := 2 * j.val + 1)
        (by omega) (by omega) (by omega) (by omega) (by rw [ha_eq i, ha_eq j, hij])
      ext; omega
    -- Here bFun i -- aFun i -- bFun (succ i), so shift aFun by cyclicSuccessor?
    -- Better: E (aFun i) (bFun i) and E (aFun i) (bFun (succ i))!
    -- Reverse index i -> (k - 1 - i) to get E (a' i) (b' i) and E (a' (succ i)) (b' i)!
    let rev : Fin k ≃ Fin k := Fin.revPerm
    let a' : Fin k ↪ Fin (n + 1) := rev.toEmbedding.trans ⟨aFun, ha_inj⟩
    let b' : Fin k ↪ Fin m := (rev.toEmbedding.trans ⟨bFun, hb_inj⟩)
    -- Wait: E (aFun j) (bFun j) and E (aFun j) (bFun (succ j))!
    -- Set b''(i) := bFun(succ i) and a''(i) := aFun(i)? Then E (a'' i) (b'' i) = E (aFun i) (bFun (succ i))
    -- and E (a'' (succ i)) (b'' i) = E (aFun (succ i)) (bFun (succ i))! BOTH HOLD!!
    have hsucc_inj : Function.Injective (cyclicSuccessor (k := k)) := by
      intro i j heq
      have hval := congr_arg Fin.val heq
      simp only [cyclicSuccessor] at hval
      by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; ext; omega
      · have hj' : j.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
      · have hi' : i.val + 1 = k := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
      · ext; omega
    let bShift : Fin k ↪ Fin m := ⟨fun i => bFun (cyclicSuccessor i), hb_inj.comp hsucc_inj⟩
    refine ⟨k, hk2, ⟨aFun, ha_inj⟩, bShift, ?_, ?_⟩
    · intro i
      have hadj := p.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
      rw [ha_eq i] at hadj
      have hnext : p.getVert (2 * i.val + 1 + 1) = Sum.inr (bFun (cyclicSuccessor i)) := by
        by_cases hlt : i.val + 1 < k
        · have hcs : (cyclicSuccessor i).val = i.val + 1 := by
            simp [cyclicSuccessor, Nat.mod_eq_of_lt hlt]
          have hidx : 2 * i.val + 1 + 1 = 2 * (cyclicSuccessor i).val := by omega
          rw [hidx, hb_eq]
        · have hik : i.val + 1 = k := by omega
          have hcs : (cyclicSuccessor i).val = 0 := by
            simp [cyclicSuccessor, hik]
          have hidx : 2 * i.val + 1 + 1 = p.length := by omega
          rw [hidx, SimpleGraph.Walk.getVert_length]
          have h0 := hb_eq (cyclicSuccessor i)
          simp only [hcs, mul_zero, SimpleGraph.Walk.getVert_zero] at h0
          exact h0
      rw [hnext] at hadj
      exact hadj
    · intro i
      have hadj := p.adj_getVert_succ (i := 2 * (cyclicSuccessor i).val) (by omega)
      rw [hb_eq (cyclicSuccessor i), ha_eq (cyclicSuccessor i)] at hadj
      exact hadj

private lemma bip_path_extract {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    {a₀ : Fin (n + 1)} {b₀ : Fin m}
    {p : (bipGraph E).Walk (Sum.inl a₀) (Sum.inr b₀)} (hp : p.IsPath)
    (hne : ¬ E a₀ b₀) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (a : Fin k ↪ Fin (n + 1)) (b : Fin k ↪ Fin m),
      a ⟨0, by omega⟩ = a₀ ∧ b ⟨k - 1, by omega⟩ = b₀ ∧
      (∀ i : Fin k, E (a i) (b i)) ∧
      (∀ i : Fin k, i.val + 1 < k → E (a (cyclicSuccessor i)) (b i)) := by
  classical
  have hodd : Odd p.length := by
    by_contra hne_odd
    have hev : Even p.length := Nat.not_odd_iff_even.mp hne_odd
    have hs := (walk_length_parity p).mpr hev
    simp [side] at hs
  rcases hodd with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    have hlen1 : p.length = 1 := by omega
    have hadj := p.adj_getVert_succ (i := 0) (by omega)
    have h0 : p.getVert 0 = Sum.inl a₀ := SimpleGraph.Walk.getVert_zero p
    have h1 : p.getVert 1 = Sum.inr b₀ :=
      (congr_arg p.getVert hlen1.symm).trans (SimpleGraph.Walk.getVert_length p)
    rw [h0, h1] at hadj
    exact hne hadj
  let k : ℕ := r + 1
  have hk2 : 2 ≤ k := by omega
  have hlen : p.length = 2 * k - 1 := by omega
  have hside_ev : ∀ i : Fin k, ∃ x : Fin (n + 1), p.getVert (2 * i.val) = Sum.inl x := by
    intro i
    have hs := (walk_getVert_side p (2 * i.val) (by omega)).1 ⟨i.val, by omega⟩
    cases hv : p.getVert (2 * i.val) with
    | inl x => exact ⟨x, rfl⟩
    | inr y => simp [hv, side] at hs
  have hside_odd : ∀ i : Fin k, ∃ y : Fin m, p.getVert (2 * i.val + 1) = Sum.inr y := by
    intro i
    have hs := (walk_getVert_side p (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
    cases hv : p.getVert (2 * i.val + 1) with
    | inr y => exact ⟨y, rfl⟩
    | inl x => simp [hv, side] at hs
  let aFun : Fin k → Fin (n + 1) := fun i => Classical.choose (hside_ev i)
  let bFun : Fin k → Fin m := fun i => Classical.choose (hside_odd i)
  have ha_eq : ∀ i : Fin k, p.getVert (2 * i.val) = Sum.inl (aFun i) :=
    fun i => Classical.choose_spec (hside_ev i)
  have hb_eq : ∀ i : Fin k, p.getVert (2 * i.val + 1) = Sum.inr (bFun i) :=
    fun i => Classical.choose_spec (hside_odd i)
  have hget_inj : ∀ s t : ℕ, s ≤ p.length → t ≤ p.length →
      p.getVert s = p.getVert t → s = t := by
    intro s t hs ht heq
    have hnodup : p.support.Nodup := hp.support_nodup
    have hs' : s < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have ht' : t < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨s, hs'⟩) (a₂ := ⟨t, ht'⟩)
      (by simpa [SimpleGraph.Walk.getVert_eq_support_getElem p hs,
        SimpleGraph.Walk.getVert_eq_support_getElem p ht] using heq)
    exact congr_arg Fin.val hinj
  have ha_inj : Function.Injective aFun := by
    intro i j hij
    have := hget_inj (2 * i.val) (2 * j.val) (by omega) (by omega) (by rw [ha_eq i, ha_eq j, hij])
    ext; omega
  have hb_inj : Function.Injective bFun := by
    intro i j hij
    have := hget_inj (2 * i.val + 1) (2 * j.val + 1) (by omega) (by omega) (by rw [hb_eq i, hb_eq j, hij])
    ext; omega
  refine ⟨k, hk2, ⟨aFun, ha_inj⟩, ⟨bFun, hb_inj⟩, ?_, ?_, ?_, ?_⟩
  · have h0 := ha_eq ⟨0, by omega⟩
    simp only [mul_zero, SimpleGraph.Walk.getVert_zero] at h0
    exact Sum.inl.inj h0.symm
  · have h1 := hb_eq ⟨k - 1, by omega⟩
    have hidx : 2 * (k - 1) + 1 = p.length := by omega
    rw [hidx, SimpleGraph.Walk.getVert_length] at h1
    exact Sum.inr.inj h1.symm
  · intro i
    have hadj := p.adj_getVert_succ (i := 2 * i.val) (by omega)
    rw [ha_eq i, hb_eq i] at hadj
    exact hadj
  · intro i hi
    have hadj := p.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
    have hcs : (cyclicSuccessor i).val = i.val + 1 := by
      simp [cyclicSuccessor, Nat.mod_eq_of_lt hi]
    have hidx : 2 * i.val + 1 + 1 = 2 * (cyclicSuccessor i).val := by omega
    rw [hb_eq i, hidx, ha_eq] at hadj
    exact hadj

private lemma tree_potentials {n m : ℕ} {E : Fin (n + 1) → Fin m → Prop}
    (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (hT : (bipGraph E).IsTree) :
    ∃ (u : Fin (n + 1) → ℝ) (v : Fin m → ℝ),
      ∀ a b, E a b → u a + v b = W a b := by
  classical
  let T := bipGraph E
  let r₀ : Bipartite n m := Sum.inl 0
  let pathTo : (z : Bipartite n m) → T.Walk z r₀ := fun z =>
    Classical.choose (hT.existsUnique_path z r₀)
  have hpathTo : ∀ z, (pathTo z).IsPath := fun z =>
    (Classical.choose_spec (hT.existsUnique_path z r₀)).1
  have hpathTo_uniq : ∀ z (q : T.Walk z r₀), q.IsPath → q = pathTo z := fun z q hq =>
    (Classical.choose_spec (hT.existsUnique_path z r₀)).2 q hq
  let pot : Bipartite n m → ℝ := fun z => altSum W (pathTo z)
  refine ⟨fun a => pot (Sum.inl a), fun b => pot (Sum.inr b), ?_⟩
  intro a b hab
  have hadj : T.Adj (Sum.inl a) (Sum.inr b) := hab
  by_cases hmem : Sum.inl a ∈ (pathTo (Sum.inr b)).support
  · -- Then cons hadj.symm (pathTo (Sum.inl a)) is a path from inr b to r₀,
    -- wait: if inl a ∈ (pathTo (inr b)).support, then pathTo (inr b) starts with inr b -> inl a!
    -- Even simpler: if inr b ∉ (pathTo (inl a)).support, then cons hadj.symm (pathTo (inl a)) is a path!
    have hnot : Sum.inr b ∉ (pathTo (Sum.inl a)).support := by
      intro hmem2
      -- Both inl a ∈ pathTo (inr b) and inr b ∈ pathTo (inl a) is impossible by length!
      let h1 := (pathTo (Sum.inr b)).takeUntil (Sum.inl a) hmem
      let h2 := (pathTo (Sum.inl a)).takeUntil (Sum.inr b) hmem2
      let hdrop1 := (pathTo (Sum.inr b)).dropUntil (Sum.inl a) hmem
      let hdrop2 := (pathTo (Sum.inl a)).dropUntil (Sum.inr b) hmem2
      have heq1 : hdrop1 = pathTo (Sum.inl a) :=
        hpathTo_uniq _ _ ((hpathTo _).dropUntil hmem)
      have heq2 : hdrop2 = pathTo (Sum.inr b) :=
        hpathTo_uniq _ _ ((hpathTo _).dropUntil hmem2)
      have hl1 : h1.length + (pathTo (Sum.inl a)).length = (pathTo (Sum.inr b)).length := by
        rw [← heq1, ← SimpleGraph.Walk.length_append]
        exact congr_arg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (pathTo (Sum.inr b)) hmem)
      have hl2 : h2.length + (pathTo (Sum.inr b)).length = (pathTo (Sum.inl a)).length := by
        rw [← heq2, ← SimpleGraph.Walk.length_append]
        exact congr_arg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (pathTo (Sum.inl a)) hmem2)
      have h1pos : 0 < h1.length := by
        by_contra h0
        have hlen0 : h1.length = 0 := by omega
        have heq_end := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        exact Sum.inr_ne_inl heq_end
      omega
    have hp_b : (SimpleGraph.Walk.cons hadj.symm (pathTo (Sum.inl a))).IsPath :=
      SimpleGraph.Walk.IsPath.cons (hpathTo (Sum.inl a)) hnot
    have heq_b : pathTo (Sum.inr b) = SimpleGraph.Walk.cons hadj.symm (pathTo (Sum.inl a)) :=
      (hpathTo_uniq _ _ hp_b).symm
    change altSum W (pathTo (Sum.inl a)) + altSum W (pathTo (Sum.inr b)) = W a b
    rw [heq_b]
    simp [altSum, edgeWeight]
  · have hp_a : (SimpleGraph.Walk.cons hadj (pathTo (Sum.inr b))).IsPath :=
      SimpleGraph.Walk.IsPath.cons (hpathTo (Sum.inr b)) hmem
    have heq_a : pathTo (Sum.inl a) = SimpleGraph.Walk.cons hadj (pathTo (Sum.inr b)) :=
      (hpathTo_uniq _ _ hp_a).symm
    change altSum W (pathTo (Sum.inl a)) + altSum W (pathTo (Sum.inr b)) = W a b
    rw [heq_a]
    simp [altSum, edgeWeight]

private lemma bip_edge_card_eq_sum_deg {n m : ℕ} (E : Fin (n + 1) → Fin m → Prop)
    [DecidableRel (bipGraph E).Adj] :
    (bipGraph E).edgeFinset.card = ∑ b : Fin m, ((bipGraph E).neighborFinset (Sum.inr b)).card := by
  classical
  let T := bipGraph E
  let pairs : Finset (Fin (n + 1) × Fin m) := Finset.univ.filter fun p => E p.1 p.2
  have h1 : T.edgeFinset.card = pairs.card := by
    refine Finset.card_bij (fun (p : Fin (n + 1) × Fin m) _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ |>.symm
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 Sum.inl_ne_inr
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        cases u with
        | inl a =>
          cases v with
          | inl a' => exact absurd he id
          | inr b => exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        | inr b =>
          cases v with
          | inl a => exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, Sym2.eq_swap⟩
          | inr b' => exact absurd he id
  have h2 : pairs.card = ∑ b : Fin m, (T.neighborFinset (Sum.inr b)).card := by
    have hpart2 : pairs.card = ∑ b : Fin m, (Finset.univ.filter fun a : Fin (n + 1) => E a b).card := by
      simp only [pairs, Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [hpart2]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.card_bij (fun (a : Fin (n + 1)) _ => Sum.inl a) ?_ ?_ ?_
    · intro a ha
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h; exact Sum.inl.inj h
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      cases u with
      | inl a => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      | inr b' => exact absurd hu id
  exact h1.trans h2

theorem spanning_tree_hyperassignments : type_of% @OMA.S_arxiv_2608_22308.main := by
  classical
  intro n m W β hβpos hβsum hgen
  by_cases hm0 : m = 0
  · subst hm0
    have hn0 : n = 0 := by simpa using hβsum.symm
    subst hn0
    have htree : (AssignmentUnion W β).IsTree := by
      refine ⟨?_, ?_⟩
      · refine ⟨fun u v => ?_⟩
        cases u with
        | inl a =>
          cases v with
          | inl a' =>
            have : a = a' := Fin.ext (by omega)
            subst this; exact SimpleGraph.Reachable.refl _
          | inr b => exact Fin.elim0 b
        | inr b => exact Fin.elim0 b
      · intro u p hp
        have hlen := hp.three_le_length
        cases p with
        | nil => exact absurd rfl hp.ne_nil
        | @cons _ w _ hadj _ =>
          cases u with
          | inl a =>
            cases w with
            | inl a' =>
              simp [AssignmentUnion, SimpleGraph.fromRel] at hadj
            | inr b => exact Fin.elim0 b
          | inr b => exact Fin.elim0 b
    exact ⟨htree, fun b => Fin.elim0 b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨x, hxP, hxmin⟩ :=
    (transPoly_compact (n := n) β).exists_isMinOn
      (transPoly_nonempty hm β hβsum) (transCost_continuous W).continuousOn
  let E : Fin (n + 1) → Fin m → Prop := fun a b => 0 < x a b
  let T : SimpleGraph (Bipartite n m) := bipGraph E
  -- Step 1: T is acyclic
  have hT_acyc : T.IsAcyclic := by
    intro u p hp
    obtain ⟨k, hk2, a, b, h1, h2⟩ := bip_cycle_extract hp
    have hlt1 := cycle_ineq hxP hxmin hgen hk2 a b h2
    -- Reverse the cycle: a'(i) = a (k - 1 - i), b'(i) = b (k - 1 - i)?
    -- Check: cyclicSuccessor (k - 1 - i) = k - i (mod k), so we want a'(succ i), b'(i) to be (a j, b j)!
    -- Let rev(i) = k - 1 - i. For i: a''(i) = a(succ(rev i)), b''(i) = b(rev i)!
    -- Then a''(succ i) = a(succ(rev(succ i))) = a(rev i)!!
    -- CHECK: rev(succ i) + 1 ≡ rev i (mod k)!
    -- If i < k - 1: succ i = i + 1, rev(i+1) = k - 2 - i, +1 = k - 1 - i = rev i!
    -- If i = k - 1: succ i = 0, rev 0 = k - 1, +1 = 0 = rev(k - 1)!
    -- YES!!
    have hsucc_inj : Function.Injective (cyclicSuccessor (k := k)) := by
      intro i j heq
      have hval := congr_arg Fin.val heq
      simp only [cyclicSuccessor] at hval
      by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; ext; omega
      · have hj' : j.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
      · have hi' : i.val + 1 = k := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
      · ext; omega
    let rev : Fin k ≃ Fin k := Fin.revPerm
    have hrev_succ : ∀ i : Fin k, cyclicSuccessor (rev (cyclicSuccessor i)) = rev i := by
      intro i
      ext
      simp only [rev, Fin.revPerm_apply, Fin.val_rev, cyclicSuccessor]
      by_cases hi : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi]
        have hlt : k - (i.val + 1 + 1) + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · have hik : i.val + 1 = k := by omega
        rw [hik, Nat.mod_self]
        have h1 : k - (0 + 1) + 1 = k := by omega
        rw [h1, Nat.mod_self]; omega
    let a' : Fin k ↪ Fin (n + 1) :=
      ⟨fun i => a (cyclicSuccessor (rev i)), a.injective.comp (hsucc_inj.comp rev.injective)⟩
    let b' : Fin k ↪ Fin m := ⟨fun i => b (rev i), b.injective.comp rev.injective⟩
    have hpos' : ∀ i : Fin k, 0 < x (a' (cyclicSuccessor i)) (b' i) := by
      intro i
      change 0 < x (a (cyclicSuccessor (rev (cyclicSuccessor i)))) (b (rev i))
      rw [hrev_succ i]
      exact h1 (rev i)
    have hlt2 := cycle_ineq hxP hxmin hgen hk2 a' b' hpos'
    have hsum1 : (∑ i : Fin k, W (a' (cyclicSuccessor i)) (b' i)) = ∑ i : Fin k, W (a i) (b i) := by
      have : ∀ i : Fin k, W (a' (cyclicSuccessor i)) (b' i) = W (a (rev i)) (b (rev i)) := by
        intro i
        change W (a (cyclicSuccessor (rev (cyclicSuccessor i)))) (b (rev i)) = _
        rw [hrev_succ i]
      simp_rw [this]
      exact Equiv.sum_comp rev (fun j : Fin k => W (a j) (b j))
    have hsum2 : (∑ i : Fin k, W (a' i) (b' i)) = ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i) := by
      exact Equiv.sum_comp rev (fun j : Fin k => W (a (cyclicSuccessor j)) (b j))
    linarith
  -- Step 2: T is connected
  have hT_conn : T.Connected := by
    refine ⟨fun u v => ?_⟩
    -- Prove every vertex is reachable from Sum.inl 0
    suffices hall : ∀ w : Bipartite n m, T.Reachable (Sum.inl 0) w from
      (hall u).symm.trans (hall v)
    let A : Finset (Fin (n + 1)) := Finset.univ.filter fun a => T.Reachable (Sum.inl 0) (Sum.inl a)
    let B : Finset (Fin m) := Finset.univ.filter fun b => T.Reachable (Sum.inl 0) (Sum.inr b)
    have h0A : (0 : Fin (n + 1)) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hA_ne : A.Nonempty := ⟨0, h0A⟩
    have hzero_out : ∀ a ∈ A, ∀ b, b ∉ B → x a b = 0 := by
      intro a ha b hb
      by_contra hne
      have hpos : 0 < x a b := lt_of_le_of_ne (hxP.1 a b) (Ne.symm hne)
      apply hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp ha).2.trans (SimpleGraph.Adj.reachable hpos)
    have hzero_in : ∀ a, a ∉ A → ∀ b ∈ B, x a b = 0 := by
      intro a ha b hb
      by_contra hne
      have hpos : 0 < x a b := lt_of_le_of_ne (hxP.1 a b) (Ne.symm hne)
      apply ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp hb).2.trans (SimpleGraph.Adj.reachable (by exact hpos))
    have hsumA : (A.card : ℝ) = ∑ a ∈ A, ∑ b ∈ B, x a b := by
      calc (A.card : ℝ) = ∑ a ∈ A, (1 : ℝ) := by simp
        _ = ∑ a ∈ A, ∑ b : Fin m, x a b := Finset.sum_congr rfl fun a _ => (hxP.2.1 a).symm
        _ = ∑ a ∈ A, ∑ b ∈ B, x a b := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact (Finset.sum_subset (Finset.subset_univ B) fun b _ hb => hzero_out a ha b hb).symm
    have hsumB : (∑ b ∈ B, (β b : ℝ)) + (B.card : ℝ) / (m : ℝ) = ∑ a ∈ A, ∑ b ∈ B, x a b := by
      calc (∑ b ∈ B, (β b : ℝ)) + (B.card : ℝ) / (m : ℝ)
          = ∑ b ∈ B, ((β b : ℝ) + 1 / (m : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ = ∑ b ∈ B, ∑ a : Fin (n + 1), x a b := Finset.sum_congr rfl fun b _ => (hxP.2.2 b).symm
        _ = ∑ b ∈ B, ∑ a ∈ A, x a b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            exact (Finset.sum_subset (Finset.subset_univ A) fun a _ ha => hzero_in a ha b hb).symm
        _ = ∑ a ∈ A, ∑ b ∈ B, x a b := Finset.sum_comm
    have hEqR : (A.card : ℝ) = (∑ b ∈ B, (β b : ℝ)) + (B.card : ℝ) / (m : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hEqNat : A.card * m = (∑ b ∈ B, β b) * m + B.card := by
      have hmul : (A.card : ℝ) * (m : ℝ) = (∑ b ∈ B, (β b : ℝ)) * (m : ℝ) + (B.card : ℝ) := by
        have := congr_arg (· * (m : ℝ)) hEqR
        rw [add_mul, div_mul_cancel₀ _ hm_pos.ne'] at this
        exact this
      exact_mod_cast hmul
    have hB_le : B.card ≤ m := by
      calc B.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ B
        _ = m := Fintype.card_fin m
    have hB_mod : m ∣ B.card := by
      have hge : ∑ b ∈ B, β b ≤ A.card := by
        by_contra hlt
        have h1 : (A.card + 1) * m ≤ (∑ b ∈ B, β b) * m := Nat.mul_le_mul_right m (by omega)
        nlinarith
      refine ⟨A.card - ∑ b ∈ B, β b, ?_⟩
      have hsub : (A.card - ∑ b ∈ B, β b) * m = A.card * m - (∑ b ∈ B, β b) * m := Nat.sub_mul _ _ _
      rw [mul_comm, hsub]
      omega
    have hB_eq_m : B.card = m := by
      by_cases hB0 : B.card = 0
      · exfalso
        have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
        rw [hB0, hBempty, Finset.sum_empty, zero_mul, add_zero] at hEqNat
        have hA0 : A.card = 0 := by nlinarith
        exact hA_ne.ne_empty (Finset.card_eq_zero.mp hA0)
      · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hB_mod
        omega
    have hB_univ : B = Finset.univ := Finset.eq_univ_of_card B (by rw [hB_eq_m, Fintype.card_fin])
    have hA_eq : A.card = n + 1 := by
      rw [hB_eq_m, hB_univ, hβsum] at hEqNat
      nlinarith
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hA_eq, Fintype.card_fin])
    intro w
    cases w with
    | inl a =>
      have : a ∈ A := by rw [hA_univ]; exact Finset.mem_univ a
      exact (Finset.mem_filter.mp this).2
    | inr b =>
      have : b ∈ B := by rw [hB_univ]; exact Finset.mem_univ b
      exact (Finset.mem_filter.mp this).2
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  -- Step 3: deg_T(inr b) = β b + 1 for every b
  have hdeg_ge : ∀ b : Fin m, β b + 1 ≤ (T.neighborFinset (Sum.inr b)).card := by
    intro b
    have hsum_nb : ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => E a b), x a b =
        (β b : ℝ) + 1 / (m : ℝ) := by
      rw [← hxP.2.2 b]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hnot : ¬ (0 < x a b) := by simpa [E] using ha
      linarith [hxP.1 a b]
    have hle1 : ∀ a : Fin (n + 1), x a b ≤ 1 := fun a => by
      have := Finset.single_le_sum (fun b' _ => hxP.1 a b') (Finset.mem_univ b)
      linarith [hxP.2.1 a]
    have hsum_le : (β b : ℝ) + 1 / (m : ℝ) ≤
        ((Finset.univ.filter fun a : Fin (n + 1) => E a b).card : ℝ) := by
      rw [← hsum_nb]
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => E a b), x a b
          ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => E a b), (1 : ℝ) :=
            Finset.sum_le_sum fun a _ => hle1 a
        _ = _ := by simp
    have hcard_eq : (Finset.univ.filter fun a : Fin (n + 1) => E a b).card =
        (T.neighborFinset (Sum.inr b)).card := by
      refine Finset.card_bij (fun (a : Fin (n + 1)) _ => Sum.inl a) ?_ ?_ ?_
      · intro a ha; rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h; exact Sum.inl.inj h
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        cases u with
        | inl a => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
        | inr b' => exact absurd hu id
    rw [hcard_eq] at hsum_le
    have hlt : (β b : ℝ) < ((T.neighborFinset (Sum.inr b)).card : ℝ) := by
      have hmR : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith
    have hltN : β b < (T.neighborFinset (Sum.inr b)).card := by exact_mod_cast hlt
    omega
  have hcard_edges : T.edgeFinset.card = n + m := by
    have h := hT_tree.card_edgeFinset
    have hV : Fintype.card (Bipartite n m) = n + 1 + m := by
      simp [Bipartite]
    omega
  have hsum_deg : ∑ b : Fin m, (T.neighborFinset (Sum.inr b)).card = ∑ b : Fin m, (β b + 1) := by
    have h1 : T.edgeFinset.card = ∑ b : Fin m, (T.neighborFinset (Sum.inr b)).card :=
      bip_edge_card_eq_sum_deg E
    rw [Finset.sum_add_distrib, hβsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hdeg_eq : ∀ b : Fin m, (T.neighborFinset (Sum.inr b)).card = β b + 1 := by
    intro b
    by_contra hne
    have hgt : β b + 1 < (T.neighborFinset (Sum.inr b)).card := lt_of_le_of_ne (hdeg_ge b) (Ne.symm hne)
    have hsum_lt : ∑ b' : Fin m, (β b' + 1) < ∑ b' : Fin m, (T.neighborFinset (Sum.inr b')).card :=
      Finset.sum_lt_sum (fun b' _ => hdeg_ge b') ⟨b, Finset.mem_univ b, hgt⟩
    omega
  -- Step 4: Potentials u, v on T with u a + v b = W a b on T and u a + v b < W a b off T
  obtain ⟨u, v, huv_eq⟩ := tree_potentials W hT_tree
  have huv_lt : ∀ a b, ¬ E a b → u a + v b < W a b := by
    intro a₀ b₀ hne
    obtain ⟨p, hp⟩ := hT_conn.exists_isPath (Sum.inl a₀) (Sum.inr b₀)
    obtain ⟨k, hk2, a, b, ha0, hb0, h1, h2⟩ := bip_path_extract hp hne
    -- We want cycle_ineq with (a', b') where all (a' (succ i), b' i) are in E!
    -- Currently: E (a i) (b i) for all i, and E (a (succ i)) (b i) for i < k - 1;
    -- only (a 0, b (k - 1)) = (a₀, b₀) is NOT in E!
    -- Reverse to put (a₀, b₀) in the PLUS side (a' i, b' i) and all E-edges in the MINUS side (a' (succ i), b' i)!
    -- Actually, check directly:
    -- Set a'(i) = a (k - 1 - i) and b'(i) = b (k - 1 - i)?
    -- No! Let's check:
    -- If a'(i) = a (rev i), b'(i) = b (rev i):
    --   plus edges: (a (rev i), b (rev i)) -> ALL in E! Wait we want (a₀, b₀) on the PLUS side!
    -- Check (a (succ (rev i)), b (rev i)) for rev i = k - 1 (i.e. i = 0):
    --   succ (k - 1) = 0, so (a 0, b (k - 1)) = (a₀, b₀)!!
    --   And for rev i < k - 1 (i.e. i > 0): (a (rev i + 1), b (rev i)) is in E!
    --   And (a' (succ i), b' i) = (a (rev i), b (rev i)) which is ALWAYS in E!!
    have hsucc_inj : Function.Injective (cyclicSuccessor (k := k)) := by
      intro i j heq
      have hval := congr_arg Fin.val heq
      simp only [cyclicSuccessor] at hval
      by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; ext; omega
      · have hj' : j.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
      · have hi' : i.val + 1 = k := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
      · ext; omega
    let rev : Fin k ≃ Fin k := Fin.revPerm
    have hrev_succ : ∀ i : Fin k, cyclicSuccessor (rev (cyclicSuccessor i)) = rev i := by
      intro i
      ext
      simp only [rev, Fin.revPerm_apply, Fin.val_rev, cyclicSuccessor]
      by_cases hi : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi]
        have hlt : k - (i.val + 1 + 1) + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · have hik : i.val + 1 = k := by omega
        rw [hik, Nat.mod_self]
        have h1 : k - (0 + 1) + 1 = k := by omega
        rw [h1, Nat.mod_self]; omega
    let a' : Fin k ↪ Fin (n + 1) :=
      ⟨fun i => a (cyclicSuccessor (rev i)), a.injective.comp (hsucc_inj.comp rev.injective)⟩
    let b' : Fin k ↪ Fin m := ⟨fun i => b (rev i), b.injective.comp rev.injective⟩
    have hpos' : ∀ i : Fin k, 0 < x (a' (cyclicSuccessor i)) (b' i) := by
      intro i
      change 0 < x (a (cyclicSuccessor (rev (cyclicSuccessor i)))) (b (rev i))
      rw [hrev_succ i]
      exact h1 (rev i)
    have hlt := cycle_ineq hxP hxmin hgen hk2 a' b' hpos'
    have hsumL : (∑ i : Fin k, W (a' (cyclicSuccessor i)) (b' i)) =
        ∑ i : Fin k, (u (a i) + v (b i)) := by
      have hstep : ∀ i : Fin k, W (a' (cyclicSuccessor i)) (b' i) = W (a (rev i)) (b (rev i)) := by
        intro i
        change W (a (cyclicSuccessor (rev (cyclicSuccessor i)))) (b (rev i)) = _
        rw [hrev_succ i]
      simp_rw [hstep]
      rw [Equiv.sum_comp rev (fun j : Fin k => W (a j) (b j))]
      refine Finset.sum_congr rfl fun j _ => (huv_eq _ _ (h1 j)).symm
    have hsumR : (∑ i : Fin k, W (a' i) (b' i)) =
        W a₀ b₀ - (u a₀ + v b₀) + ∑ i : Fin k, (u (a i) + v (b i)) := by
      have hre : (∑ i : Fin k, W (a' i) (b' i)) =
          ∑ j : Fin k, W (a (cyclicSuccessor j)) (b j) :=
        Equiv.sum_comp rev (fun j : Fin k => W (a (cyclicSuccessor j)) (b j))
      rw [hre]
      let jLast : Fin k := ⟨k - 1, by omega⟩
      have hsucc_last : cyclicSuccessor jLast = ⟨0, by omega⟩ := by
        ext
        have hk1 : k - 1 + 1 = k := by omega
        simp [cyclicSuccessor, jLast, hk1]
      have hsplit : ∑ j : Fin k, W (a (cyclicSuccessor j)) (b j) =
          W (a (cyclicSuccessor jLast)) (b jLast) +
          ∑ j ∈ Finset.univ.erase jLast, W (a (cyclicSuccessor j)) (b j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ jLast)).symm
      rw [hsplit, hsucc_last, ha0, hb0]
      have herase : ∑ j ∈ Finset.univ.erase jLast, W (a (cyclicSuccessor j)) (b j) =
          ∑ j ∈ Finset.univ.erase jLast, (u (a (cyclicSuccessor j)) + v (b j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j.val + 1 < k := by
          have hne_last : j ≠ jLast := (Finset.mem_erase.mp hj).1
          have : j.val ≠ k - 1 := fun h => hne_last (Fin.ext h)
          omega
        exact (huv_eq _ _ (h2 j hjlt)).symm
      rw [herase]
      have hfull : (u a₀ + v b₀) + ∑ j ∈ Finset.univ.erase jLast, (u (a (cyclicSuccessor j)) + v (b j)) =
          ∑ j : Fin k, (u (a (cyclicSuccessor j)) + v (b j)) := by
        have := Finset.add_sum_erase Finset.univ
          (fun j : Fin k => u (a (cyclicSuccessor j)) + v (b j)) (Finset.mem_univ jLast)
        rw [hsucc_last, ha0, hb0] at this
        exact this
      have hperm : ∑ j : Fin k, (u (a (cyclicSuccessor j)) + v (b j)) =
          ∑ j : Fin k, (u (a j) + v (b j)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        have hbij : Function.Bijective (cyclicSuccessor (k := k)) :=
          (Finite.injective_iff_bijective).mp hsucc_inj
        exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun j : Fin k => u (a j))
      linarith
    linarith
  -- Step 5: For every r, orient T toward inl r to get an optimal assignment f_r using only edges of T
  have hex_opt_on_T : ∀ r : Fin (n + 1), ∃ f : LeftAfter r → Fin m,
      HasCapacities β f ∧ (∀ a : LeftAfter r, E a.val (f a)) ∧
      (∀ (a : Fin (n + 1)) (h : a ≠ r) (b : Fin m),
        E a b → E r b → f ⟨a, h⟩ = b) := by
    intro r
    let pathR : (z : Bipartite n m) → T.Walk z (Sum.inl r) := fun z =>
      Classical.choose (hT_tree.existsUnique_path z (Sum.inl r))
    have hpathR : ∀ z, (pathR z).IsPath := fun z =>
      (Classical.choose_spec (hT_tree.existsUnique_path z (Sum.inl r))).1
    have hpathR_uniq : ∀ z (q : T.Walk z (Sum.inl r)), q.IsPath → q = pathR z := fun z q hq =>
      (Classical.choose_spec (hT_tree.existsUnique_path z (Sum.inl r))).2 q hq
    have hwalk_cons : ∀ {u v : Bipartite n m} (p : T.Walk u v), u ≠ v →
        ∃ (w : Bipartite n m) (hadj : T.Adj u w) (rest : T.Walk w v),
          p = SimpleGraph.Walk.cons hadj rest := by
      intro u v p hne
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩
    -- For every a ≠ r, pathR (Sum.inl a) is non-nil, so its first step goes to some inr b
    have hfirst_a : ∀ a : LeftAfter r, ∃ b : Fin m, ∃ (hadj : T.Adj (Sum.inl a.val) (Sum.inr b))
        (rest : T.Walk (Sum.inr b) (Sum.inl r)),
        pathR (Sum.inl a.val) = SimpleGraph.Walk.cons hadj rest := by
      intro a
      obtain ⟨w, hadj, rest, hp⟩ := hwalk_cons (pathR (Sum.inl a.val)) (fun h => a.property (Sum.inl.inj h))
      cases w with
      | inl a' => exact absurd hadj id
      | inr b => exact ⟨b, hadj, rest, hp⟩
    let f : LeftAfter r → Fin m := fun a => Classical.choose (hfirst_a a)
    have hf_spec : ∀ a : LeftAfter r, ∃ (hadj : T.Adj (Sum.inl a.val) (Sum.inr (f a)))
        (rest : T.Walk (Sum.inr (f a)) (Sum.inl r)),
        pathR (Sum.inl a.val) = SimpleGraph.Walk.cons hadj rest :=
      fun a => Classical.choose_spec (hfirst_a a)
    have hf_edge : ∀ a : LeftAfter r, E a.val (f a) := fun a => (hf_spec a).choose
    -- For every b : Fin m, pathR (Sum.inr b) starts with some unique parent a_b : Fin (n + 1)
    have hfirst_b : ∀ b : Fin m, ∃ a : Fin (n + 1), ∃ (hadj : T.Adj (Sum.inr b) (Sum.inl a))
        (rest : T.Walk (Sum.inl a) (Sum.inl r)),
        pathR (Sum.inr b) = SimpleGraph.Walk.cons hadj rest := by
      intro b
      obtain ⟨w, hadj, rest, hp⟩ := hwalk_cons (pathR (Sum.inr b)) Sum.inr_ne_inl
      cases w with
      | inr b' => exact absurd hadj id
      | inl a => exact ⟨a, hadj, rest, hp⟩
    let par : Fin m → Fin (n + 1) := fun b => Classical.choose (hfirst_b b)
    have hpar_spec : ∀ b : Fin m, ∃ (hadj : T.Adj (Sum.inr b) (Sum.inl (par b)))
        (rest : T.Walk (Sum.inl (par b)) (Sum.inl r)),
        pathR (Sum.inr b) = SimpleGraph.Walk.cons hadj rest :=
      fun b => Classical.choose_spec (hfirst_b b)
    have hpar_edge : ∀ b : Fin m, E (par b) b := fun b => (hpar_spec b).choose
    -- Characterize {a : LeftAfter r | f a = b}: it is exactly {a ≠ r | E a b ∧ a ≠ par b}
    have hchar : ∀ (a : LeftAfter r) (b : Fin m), f a = b ↔ (E a.val b ∧ a.val ≠ par b) := by
      intro a b
      constructor
      · intro hfab
        subst hfab
        refine ⟨hf_edge a, ?_⟩
        intro heq
        rcases hf_spec a with ⟨hadj1, rest1, h1⟩
        rcases hpar_spec (f a) with ⟨hadj2, rest2, h2⟩
        have hlen1 : (pathR (Sum.inl a.val)).length = rest1.length + 1 := by
          rw [h1, SimpleGraph.Walk.length_cons]
        have hlen2 : (pathR (Sum.inr (f a))).length = rest2.length + 1 := by
          rw [h2, SimpleGraph.Walk.length_cons]
        have hrest1_eq : rest1 = pathR (Sum.inr (f a)) :=
          hpathR_uniq _ _ (by
            have := hpathR (Sum.inl a.val)
            rw [h1] at this
            exact this.of_cons)
        have hrest2_eq : rest2 = pathR (Sum.inl (par (f a))) :=
          hpathR_uniq _ _ (by
            have := hpathR (Sum.inr (f a))
            rw [h2] at this
            exact this.of_cons)
        rw [hrest1_eq] at hlen1
        rw [hrest2_eq, ← heq] at hlen2
        omega
      · rintro ⟨hab, hne_par⟩
        have hnot_mem : Sum.inl a.val ∉ (pathR (Sum.inr b)).support := by
          intro hmem
          rcases hpar_spec b with ⟨hadj2, rest2, h2⟩
          have hmem_rest : Sum.inl a.val ∈ rest2.support := by
            rw [h2] at hmem
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left Sum.inl_ne_inr
          have hrest2_path : rest2.IsPath := by
            have := hpathR (Sum.inr b)
            rw [h2] at this
            exact this.of_cons
          have hnot_b : Sum.inr b ∉ rest2.support := by
            have := hpathR (Sum.inr b)
            rw [h2] at this
            exact (SimpleGraph.Walk.cons_isPath_iff _ _).mp this |>.2
          let sub : T.Walk (Sum.inl (par b)) (Sum.inl a.val) := rest2.takeUntil (Sum.inl a.val) hmem_rest
          have hsub_path : sub.IsPath := hrest2_path.takeUntil hmem_rest
          have hsub_not_b : Sum.inr b ∉ sub.support := fun h =>
            hnot_b (SimpleGraph.Walk.support_takeUntil_subset_support rest2 hmem_rest h)
          let w1 : T.Walk (Sum.inr b) (Sum.inl a.val) := SimpleGraph.Walk.cons hadj2 sub
          have hw1_path : w1.IsPath := SimpleGraph.Walk.IsPath.cons hsub_path hsub_not_b
          let cyc : T.Walk (Sum.inr b) (Sum.inr b) :=
            SimpleGraph.Walk.cons (show T.Adj (Sum.inr b) (Sum.inl a.val) from hab) w1.reverse
          have hcyc : cyc.IsCycle := by
            rw [SimpleGraph.Walk.cons_isCycle_iff]
            refine ⟨hw1_path.reverse, ?_⟩
            intro he
            have hmem_e : s(Sum.inr b, Sum.inl a.val) ∈ w1.edges := by
              simpa [SimpleGraph.Walk.edges_reverse] using he
            simp only [w1, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_e
            rcases hmem_e with he1 | he2
            · rw [Sym2.eq_iff] at he1
              rcases he1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact hne_par (Sum.inl.inj h)
              · exact absurd h Sum.inr_ne_inl
            · have hb_in := SimpleGraph.Walk.fst_mem_support_of_mem_edges sub he2
              exact hsub_not_b hb_in
          exact hT_acyc cyc hcyc
        have hp_a : (SimpleGraph.Walk.cons (show T.Adj (Sum.inl a.val) (Sum.inr b) from hab)
            (pathR (Sum.inr b))).IsPath :=
          SimpleGraph.Walk.IsPath.cons (hpathR (Sum.inr b)) hnot_mem
        have heq_a : pathR (Sum.inl a.val) =
            SimpleGraph.Walk.cons (show T.Adj (Sum.inl a.val) (Sum.inr b) from hab)
              (pathR (Sum.inr b)) :=
          (hpathR_uniq _ _ hp_a).symm
        rcases hf_spec a with ⟨hadj1, rest1, h1⟩
        rw [h1] at heq_a
        have hv1 := congr_arg (fun q => q.getVert 1) heq_a
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hv1
        exact Sum.inr.inj hv1
    have hcap : HasCapacities β f := by
      intro b
      have hr_par : E r b → par b = r := by
        intro hrb
        have hp1 : (SimpleGraph.Walk.cons (show T.Adj (Sum.inr b) (Sum.inl r) from hrb)
            SimpleGraph.Walk.nil).IsPath := by
          refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
          simp
        have heq1 := (hpathR_uniq _ _ hp1).symm
        rcases hpar_spec b with ⟨_, _, h2⟩
        rw [h2] at heq1
        have hv1 := congr_arg (fun q => q.getVert 1) heq1
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hv1
        exact Sum.inl.inj hv1
      have hset_card : ({a : LeftAfter r | f a = b} : Set (LeftAfter r)).ncard =
          ((T.neighborFinset (Sum.inr b)).erase (Sum.inl (par b))).card := by
        rw [Set.ncard_eq_toFinset_card']
        refine Finset.card_bij (fun (a : LeftAfter r) _ => Sum.inl a.val) ?_ ?_ ?_
        · intro a ha
          have hfab : f a = b := by simpa using ha
          have ⟨hab, hne⟩ := (hchar a b).mp hfab
          exact Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h),
            (SimpleGraph.mem_neighborFinset T _ _).mpr hab⟩
        · intro a₁ _ a₂ _ h
          exact Subtype.ext (Sum.inl.inj h)
        · intro u hu
          rcases Finset.mem_erase.mp hu with ⟨hne, hnb⟩
          rw [SimpleGraph.mem_neighborFinset] at hnb
          cases u with
          | inr b' => exact absurd hnb id
          | inl a =>
            have har : a ≠ r := by
              intro hEq
              subst hEq
              exact hne (congr_arg Sum.inl (hr_par hnb).symm)
            refine ⟨⟨a, har⟩, ?_, rfl⟩
            have hfab : f ⟨a, har⟩ = b := (hchar ⟨a, har⟩ b).mpr ⟨hnb, fun h => hne (congr_arg Sum.inl h)⟩
            simpa using hfab
      have hpar_mem : Sum.inl (par b) ∈ T.neighborFinset (Sum.inr b) :=
        (SimpleGraph.mem_neighborFinset T _ _).mpr (show T.Adj (Sum.inr b) (Sum.inl (par b)) from hpar_edge b)
      rw [hset_card, Finset.card_erase_of_mem hpar_mem, hdeg_eq b]
      omega
    refine ⟨f, hcap, hf_edge, ?_⟩
    intro a har b hab hrb
    have hpar_eq : par b = r := by
      have hp1 : (SimpleGraph.Walk.cons (show T.Adj (Sum.inr b) (Sum.inl r) from hrb)
          SimpleGraph.Walk.nil).IsPath := by
        refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
        simp
      have heq1 := (hpathR_uniq _ _ hp1).symm
      rcases hpar_spec b with ⟨_, _, h2⟩
      rw [h2] at heq1
      have hv1 := congr_arg (fun q => q.getVert 1) heq1
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hv1
      exact Sum.inl.inj hv1
    exact (hchar ⟨a, har⟩ b).mpr ⟨hab, by rw [hpar_eq]; exact har⟩
  -- Step 6: Prove AssignmentUnion W β = T!
  have hcost_lb : ∀ (r : Fin (n + 1)) (g : LeftAfter r → Fin m), HasCapacities β g →
      (∑ a : LeftAfter r, u a.val) + ∑ b : Fin m, (β b : ℝ) * v b ≤ AssignmentCost W g ∧
      ((∀ a : LeftAfter r, E a.val (g a)) →
        AssignmentCost W g = (∑ a : LeftAfter r, u a.val) + ∑ b : Fin m, (β b : ℝ) * v b) ∧
      ((∃ a : LeftAfter r, ¬ E a.val (g a)) →
        (∑ a : LeftAfter r, u a.val) + ∑ b : Fin m, (β b : ℝ) * v b < AssignmentCost W g) := by
    intro r g hg
    have hsum_v : ∑ a : LeftAfter r, v (g a) = ∑ b : Fin m, (β b : ℝ) * v b := by
      calc ∑ a : LeftAfter r, v (g a)
          = ∑ b : Fin m, ∑ a ∈ Finset.univ.filter (fun a : LeftAfter r => g a = b), v (g a) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        _ = ∑ b : Fin m, ((Finset.univ.filter (fun a : LeftAfter r => g a = b)).card : ℝ) * v b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have h1 : ∑ a ∈ Finset.univ.filter (fun a : LeftAfter r => g a = b), v (g a) =
                  ∑ _a ∈ Finset.univ.filter (fun a : LeftAfter r => g a = b), v b :=
                Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
              rw [h1, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ b : Fin m, (β b : ℝ) * v b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hc : (Finset.univ.filter (fun a : LeftAfter r => g a = b)).card = β b := by
                have := hg b
                rwa [Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at this
              rw [hc]
    have hle_pt : ∀ a : LeftAfter r, u a.val + v (g a) ≤ W a.val (g a) := fun a => by
      by_cases hE : E a.val (g a)
      · exact le_of_eq (huv_eq _ _ hE)
      · exact le_of_lt (huv_lt _ _ hE)
    refine ⟨?_, ?_, ?_⟩
    · unfold AssignmentCost
      rw [← hsum_v, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => hle_pt a
    · intro hall
      unfold AssignmentCost
      rw [← hsum_v, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (huv_eq _ _ (hall a)).symm
    · rintro ⟨a₀, ha₀⟩
      unfold AssignmentCost
      rw [← hsum_v, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun a _ => hle_pt a) ⟨a₀, Finset.mem_univ a₀, huv_lt _ _ ha₀⟩
  have huses_iff : ∀ a b, UsesEdge W β a b ↔ E a b := by
    intro a b
    constructor
    · rintro ⟨r, har, g, ⟨hgcap, hgmin⟩, hgab⟩
      by_contra hnotE
      obtain ⟨f, hfcap, hfE, _⟩ := hex_opt_on_T r
      have hf_eq := (hcost_lb r f hfcap).2.1 hfE
      have hg_gt := (hcost_lb r g hgcap).2.2 ⟨⟨a, har⟩, by rw [hgab]; exact hnotE⟩
      have hle := hgmin f hfcap
      linarith
    · intro hab
      -- Pick r ∈ neighborFinset (Sum.inr b) with r ≠ a (exists since card = β b + 1 ≥ 2)
      have hcard2 : 2 ≤ (T.neighborFinset (Sum.inr b)).card := by
        have := hβpos b
        have := hdeg_eq b
        omega
      have hex_other : ∃ u ∈ T.neighborFinset (Sum.inr b), u ≠ Sum.inl a := by
        have ha_mem : Sum.inl a ∈ T.neighborFinset (Sum.inr b) :=
          (SimpleGraph.mem_neighborFinset T _ _).mpr (show T.Adj (Sum.inr b) (Sum.inl a) from hab)
        have hpos_er : 0 < ((T.neighborFinset (Sum.inr b)).erase (Sum.inl a)).card := by
          rw [Finset.card_erase_of_mem ha_mem]
          omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_er
        exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
      rcases hex_other with ⟨u, hu_nb, hu_ne⟩
      rw [SimpleGraph.mem_neighborFinset] at hu_nb
      cases u with
      | inr b' => exact absurd hu_nb id
      | inl r =>
        have har : a ≠ r := fun h => hu_ne (congr_arg Sum.inl h.symm)
        obtain ⟨f, hfcap, hfE, hfab⟩ := hex_opt_on_T r
        have hf_opt : IsOptimal W β f := by
          refine ⟨hfcap, fun g hgcap => ?_⟩
          rw [(hcost_lb r f hfcap).2.1 hfE]
          exact (hcost_lb r g hgcap).1
        exact ⟨r, har, f, hf_opt, hfab a har b hab hu_nb⟩
  have hG_eq_T : AssignmentUnion W β = T := by
    ext u v
    cases u <;> cases v <;> simp [AssignmentUnion, SimpleGraph.fromRel, T, bipGraph, huses_iff]
  rw [hG_eq_T]
  refine ⟨hT_tree, fun b => ?_⟩
  rw [← hdeg_eq b, Set.ncard_eq_toFinset_card']
  congr 1

end OMA.P_arxiv_2608_22308

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22308.main :=
  OMA.P_arxiv_2608_22308.spanning_tree_hyperassignments
