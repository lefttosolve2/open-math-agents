import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The three-edge matching bound by an exchange with the unused point

The target is the strict middle range for k = 3 and r ≥ 6. The theorem
`all_three` below gives every r ≥ 3 and every n ≥ 3r+1 from the same
three hypotheses.

* H1 describes the normalized point degrees of a possible violation at
  n = 3r+1. We have already shifted and trimmed the family to the exact
  two-star size. It still admits one more member. This last condition
  rules out a complete two-star, which would not obey the two-point cap.
* H2 asks for a disjointness estimate for two uniform rows. Let K be
  disjoint averaging and f the family indicator. On hits Kf ≤ b by
  the intersecting family bound on 2r+1 labels. The first nonconstant
  eigenvalue of K is -b and all later eigenvalues lie in [-g,e]. Thus
  the mean square of Kf-cf is bounded by M. H2 tests this against
  minorants affine in the disjoint mean T. It does not require shifting.
* H3 is a real separation problem. It has no hypergraph in its statement.
  For each admissible label vector l the test is evaluated at a pair of
  labels i,j, with two nonactive row scores free. The other two real
  coordinates are the label scores l i and l j. A swap acts only on the
  active row. Up to exchanging the two spectators there are seven flag
  patterns. The functions h and p are separate on hits and misses.
  The function G multiplies three conditionally centered expressions.
  The potential D needs positive mean over distinct ordered labels.

One route to H1 uses the disjointness spectrum also on the 3r and 3r-1
ordinary points after removing one or both of the most frequent labels.
A route to H3 uses piecewise cubic functions and exact interval bounds.
These remaining estimates are hypotheses here.

This file proves the reduction. It constructs the permutation experiment,
proves the exchange inequality including ties, proves cancellation of
all auxiliary potentials, and closes the rank and host inductions.
The last-vertex recurrence is also used in D.-A. Bence-Muk, arXiv:2612.17085.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

def H1 : Prop :=
  ∀ (r n : ℕ), 3 ≤ r → n = 3*r+1 →
  let m : ℝ := r
  let N : ℝ := n
  let μ := (5*m+1)/(3*N)
  let β := (2*m+1)/(3*N)
  let d := (2*m+1)/(3*m)
  ∀ F : Finset (Finset (Fin n)), (∀ E ∈ F, #E = r) →
  ¬ F.HasHypergraphMatching 3 →
  (∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
  #F = n.choose r - (n-2).choose r →
  (∃ B, #B = r ∧ B ∉ F ∧ ¬ (insert B F).HasHypergraphMatching 3) →
  let f := fun (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) =>
    if A.map π.toEmbedding ∈ F then (1 : ℝ) else 0
  ∃ (s : ℝ) (l : Fin n → ℝ),
  0 < s ∧ s ≤ 1/2 ∧ 27/250 < 2*s^2/(9*β) ∧
  Antitone l ∧ β * (∑ i, l i^2) = 1 ∧
  (∀ i, -(m+1)/N ≤ s*l i ∧ l i < 3/2 ∧
     2*(99*(s*l i)^2+273*s*l i-10)<2187*s^2) ∧
  (∀ i j, i < j → 0 ≤ l j →
     let x := (l i+l j)/2
     let y := (l i-l j)/2
     x ≤ 1.189 ∧ 2*x ≤ 1/s ∧ 3*l i/2 ≤ 1/s ∧
     27*y^2-69*x^2+(6*y+88*x)/s-16/s^2 ≤ 243/4) ∧
  (∑ i, l i) = 0 ∧
  (∀ A : Finset (Fin n), #A = r → ∀ i (w : Fin n → ℝ),
    ∑ π : Equiv.Perm (Fin n), w (π i) * (f A π - μ -
       (if i ∈ A then d else -1/3)*s*l (π i)) = 0) ∧
  (∀ A : Finset (Fin n), #A = r →
    let x := fun (π : Equiv.Perm (Fin n)) => ∑ i ∈ A, l (π i)
    (∑ π, (f A π - μ)) = 0 ∧ (∑ π, (f A π*x π - s)) = 0 ∧
    (∑ π, (x π^2 - 1)) = 0)

def H2 : Prop :=
  ∀ (r n : ℕ), 3 ≤ r → n = 3*r+1 →
  let m : ℝ := r
  let N : ℝ := n
  let μ := (5*m+1)/(3*N)
  let β := (2*m+1)/(3*N)
  let d := (2*m+1)/(3*m)
  ∀ F : Finset (Finset (Fin n)), (∀ E ∈ F, #E = r) →
  ¬ F.HasHypergraphMatching 3 →
  let f := fun (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) =>
    if A.map π.toEmbedding ∈ F then (1 : ℝ) else 0
  ∀ (s : ℝ) (l : Fin n → ℝ), (∑ i, l i) = 0 → β * (∑ i, l i^2) = 1 →
  (∀ A : Finset (Fin n), #A = r → ∀ i (w : Fin n → ℝ),
    ∑ π : Equiv.Perm (Fin n), w (π i) * (f A π - μ -
       (if i ∈ A then d else -1/3)*s*l (π i)) = 0) →
  let b := m/(2*m+1)
  let e := (m-1)/(4*m+2)
  let g := e*(m-2)/(2*m-1)
  let c := (e-g)/2
  let a := (e+g)/2
  let M := ((1-c)^2-a^2)*μ^2+((b+c)^2-a^2)*s^2+a^2*μ
  ∀ (h p : ℝ → ℝ → ℝ),
  (∀ q ∈ ({0,1} : Set ℝ), ∀ x T : ℝ, 0 ≤ T → T ≤ 1 → q*T ≤ b →
    2*(T-c*q)*h q x+p q x ≤ (T-c*q)^2) →
  ∀ A B : Finset (Fin n), #A = r → #B = r → Disjoint A B →
    ∑ π : Equiv.Perm (Fin n),
     ((2*f B π - 2*c*f A π)*h (f A π) (∑ i ∈ A, l (π i))+
       p (f A π) (∑ i ∈ A, l (π i)) - M) ≤ 0

def H3 : Prop :=
  ∀ (r n : ℕ), 3 ≤ r → n = 3*r+1 →
  let m : ℝ := r
  let N : ℝ := n
  let μ := (5*m+1)/(3*N)
  let β := (2*m+1)/(3*N)
  let d := (2*m+1)/(3*m)
  ∀ (s : ℝ) (l : Fin n → ℝ),
  0 < s → s ≤ 1/2 → 27/250 < 2*s^2/(9*β) →
  Antitone l → β * (∑ i, l i^2) = 1 →
  (∀ i, -(m+1)/N ≤ s*l i ∧ l i < 3/2 ∧
     2*(99*(s*l i)^2+273*s*l i-10)<2187*s^2) →
  (∀ i j, i < j → 0 ≤ l j →
     let x := (l i+l j)/2
     let y := (l i-l j)/2
     x ≤ 1.189 ∧ 2*x ≤ 1/s ∧ 3*l i/2 ≤ 1/s ∧
     27*y^2-69*x^2+(6*y+88*x)/s-16/s^2 ≤ 243/4) →
  (∑ i, l i) = 0 →
  let b := m/(2*m+1)
  let e := (m-1)/(4*m+2)
  let g := e*(m-2)/(2*m-1)
  let c := (e-g)/2
  let a := (e+g)/2
  let M := ((1-c)^2-a^2)*μ^2+((b+c)^2-a^2)*s^2+a^2*μ
  let V := Fin 3 → ℝ
  ∃ (h p : ℝ → ℝ → ℝ) (G : V → V → V) (w t u v : Fin n → ℝ)
    (D : Fin n → Fin n → ℝ),
  (∀ q ∈ ({0,1} : Set ℝ), ∀ x T : ℝ, 0 ≤ T → T ≤ 1 → q*T ≤ b →
    2*(T-c*q)*h q x+p q x ≤ (T-c*q)^2) ∧
  (∀ i j, i ≠ j → 0 < ∑ π : Equiv.Perm (Fin n), D (π i) (π j)) ∧
  let J := fun (i j : Fin n) (k : Fin 3) (q x : V) =>
    let A := (N-1)*l i^2+l j^2
    w i*(q k-μ-d*s*l i)-w j*(q k-μ+s*l j/3)-D i j+
    ∑ z, (A*(((∑ y, q y)-q z-2*c*q z)*h (q z) (x z)+p (q z) (x z)-M)+
      ((N-1)*t i+t j)*(q z-μ)+((N-1)*u i+u j)*(q z*x z-s)+
      ((N-1)*v i+v j)*(x z^2-1)+
      G q x z*(A*x z-(N-1)*((if k=z then 1 else 0)-m/N)*(l i-l j)/β))
  ∀ i j, i < j → ∀ k (q x a b : V),
    (∀ z, q z ∈ ({0,1} : Set ℝ) ∧ a z ∈ ({0,1} : Set ℝ)) →
    (∑ z, q z) ≤ 2 → (∑ z, x z) = -l j → (∑ z, b z) = -l i →
    a k ≤ q k → (∀ z, z ≠ k → q z = a z ∧ x z = b z) →
    0 ≤ J i j k q x + J j i k a b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Astra 10's copy of the shifting and extension lemmas from the merged R2
-- reduction by @aptimass, @Mapika and collaborators.
namespace Support2

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

section Induct

variable {n : ℕ}

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

section Gen

variable {n : ℕ}

theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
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

/-- A family on Fin n supported on [m] is counted by f m. -/
theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) (hM : ¬ G.HasHypergraphMatching k) :
    G.card ≤ Erdos1020.f m r k := by
  classical
  set emb := Fin.castLEEmb hmn
  let pre : Finset (Fin n) → Finset (Fin m) := fun e => e.preimage emb emb.injective.injOn
  have hpre : ∀ e ∈ G, (pre e).map emb = e := fun e he => map_preimage_eq m hmn e (hG e he).2
  set G' := G.image pre
  have hinj : Set.InjOn pre (G : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [← hpre a ha, ← hpre b hb]
    simp only [pre] at hab ⊢
    rw [hab]
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hG'r : ∀ e' ∈ G', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [← card_map emb, hpre e he]
    exact (hG e he).1
  have hM' : ¬ G'.HasHypergraphMatching k := by
    rintro ⟨M', hM'G, hM'c, hM'd⟩
    apply hM
    refine ⟨M'.image (fun e' => e'.map emb), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hM'G he')
      rw [hpre e he]; exact he
    · rw [card_image_of_injective _ (map_injective emb), hM'c]
    · rw [coe_image]
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
      rw [disjoint_map]
      exact hM'd ha hb (fun h => hxy (by rw [h]))
  rw [← hcard]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin m)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  refine ⟨?_, hM'⟩
  rw [mem_powerset]
  intro e he
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hG'r e he⟩

/-- the link of the top vertex v = m of a shifted family has no k-matching once 3k ≤ m -/
theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) (hM : ¬ G.HasHypergraphMatching k)
    (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert (⟨m, hmn⟩ : Fin n) e ∈ G) :
    ¬ L.HasHypergraphMatching k := by
  classical
  rintro ⟨M, hML, hMc, hMd⟩
  set v : Fin n := ⟨m, hmn⟩ with hv
  set U := M.biUnion id with hUdef
  have hU : U.card ≤ r * k := by
    calc U.card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, r := sum_congr rfl (fun e he => (hL e (hML he)).1)
      _ = r * k := by rw [sum_const, smul_eq_mul, hMc, mul_comm]
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  have hAv : k ≤ (Rm \ U).card := by
    have h1 := le_card_sdiff U Rm
    rw [card_lt m hmn.le] at h1
    have : (r + 1) * k = r * k + k := by ring
    generalize r * k = P at hU hm this
    omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hAv
  have hcardeq : Fintype.card {x // x ∈ M} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hMc, hCc]
  let g : {x // x ∈ M} ≃ {x // x ∈ C} := Fintype.equivOfCardEq hcardeq
  have hgC : ∀ e : {x // x ∈ M}, (g e).1 ∈ Rm ∧ (g e).1 ∉ U := by
    intro e
    have := hCA (g e).2
    exact mem_sdiff.mp this
  have hgnot : ∀ e e' : {x // x ∈ M}, (g e).1 ∉ e'.1 := by
    intro e e' hc
    exact (hgC e).2 (mem_biUnion.mpr ⟨e'.1, e'.2, hc⟩)
  let φ : {x // x ∈ M} → Finset (Fin n) := fun e => insert (g e).1 e.1
  have hφd : ∀ e1 e2 : {x // x ∈ M}, e1 ≠ e2 → Disjoint (φ e1) (φ e2) := by
    intro e1 e2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [φ, mem_insert] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hne (g.injective (Subtype.ext (h1.symm.trans h2)))
    · exact hgnot e1 e2 (h1 ▸ h2)
    · exact hgnot e2 e1 (h2 ▸ h1)
    · exact disjoint_left.mp (hMd e1.2 e2.2 (fun h => hne (Subtype.ext h))) h1 h2
  have hφinj : Function.Injective φ := by
    intro e1 e2 h
    by_contra hne
    have hd := hφd e1 e2 hne
    rw [h, disjoint_self_iff_empty] at hd
    have : (g e2).1 ∈ φ e2 := mem_insert_self _ _
    rw [hd] at this
    simp at this
  have hφG : ∀ e : {x // x ∈ M}, φ e ∈ G := by
    intro e
    obtain ⟨-, hlt, hins⟩ := hL e.1 (hML e.2)
    set c := (g e).1
    have hcm : (c : ℕ) < m := by
      have := (hgC e).1
      simp only [Rm, mem_filter, mem_univ, true_and] at this
      exact this
    have hcv : c < v := by
      show (c : ℕ) < m
      exact hcm
    have hvnot : v ∉ e.1 := by
      intro hve
      have := hlt v hve
      simp [hv] at this
    have hcnot : c ∉ insert v e.1 := by
      rw [mem_insert, not_or]
      exact ⟨ne_of_lt hcv, hgnot e e⟩
    have := hG (insert v e.1) hins c v hcv hcnot (mem_insert_self _ _)
    convert this using 1
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr h, ?_⟩
        rw [h]; exact ne_of_lt hcv
      · refine ⟨Or.inl (Or.inr h), ?_⟩
        rintro rfl; exact hvnot h
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd h hx
      · exact Or.inr h
      · exact Or.inl h
  apply hM
  refine ⟨M.attach.image φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx
    exact hφG e
  · rw [card_image_of_injective _ hφinj, card_attach, hMc]
  · rw [coe_image]
    rintro x ⟨a, -, rfl⟩ y ⟨b, -, rfl⟩ hxy
    exact hφd a b (fun h => hxy (by rw [h]))

theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1))
    (G : Finset (Finset (Fin n))) (hG3 : ∀ e ∈ G, e.card = r + 1)
    (hGM : ¬ G.HasHypergraphMatching k)
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) :
    ∀ m, m0 ≤ m → m ≤ n →
      (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m)).card +
        (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hmn
    have := transport m0 (r + 1) k hmn (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m0))
      (fun e he => ⟨hG3 e (filter_subset _ _ he), (mem_filter.mp he).2⟩)
      (fun ⟨M, hMG, hMc, hMd⟩ => hGM ⟨M, hMG.trans (filter_subset _ _), hMc, hMd⟩)
    omega
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    have hmlt : m < n := by omega
    set v : Fin n := ⟨m, hmlt⟩ with hv
    set Fm := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m) with hFm
    set Fm1 := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m + 1) with hFm1
    set Top := Fm1.filter (fun A => v ∈ A) with hTop
    have hrest : Fm1.filter (fun A => ¬ v ∈ A) = Fm := by
      ext A
      simp only [hFm, hFm1, mem_filter]
      constructor
      · rintro ⟨⟨hAG, hA⟩, hvA⟩
        refine ⟨hAG, fun x hx => ?_⟩
        have h1 := hA x hx
        have h2 : x ≠ v := fun h => hvA (h ▸ hx)
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rintro ⟨hAG, hA⟩
        refine ⟨⟨hAG, fun x hx => by have := hA x hx; omega⟩, fun hvA => ?_⟩
        have := hA v hvA
        simp [hv] at this
    have hsplit : Top.card + Fm.card = Fm1.card := by
      rw [← hrest]
      exact card_filter_add_card_filter_not _
    set L := Top.image (fun A => A.erase v) with hLdef
    have hLc : L.card = Top.card := by
      apply card_image_of_injOn
      intro A hA B hB h
      have hvA := (mem_filter.mp hA).2
      have hvB := (mem_filter.mp hB).2
      simp only at h
      rw [← insert_erase hvA, ← insert_erase hvB, h]
    have hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert v e ∈ G := by
      intro e he
      obtain ⟨A, hA, rfl⟩ := mem_image.mp he
      have hvA := (mem_filter.mp hA).2
      have hA1 := (mem_filter.mp hA).1
      have hAG := (mem_filter.mp hA1).1
      have hAlt := (mem_filter.mp hA1).2
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hvA, hG3 A hAG, Nat.add_sub_cancel]
      · intro x hx
        have h1 := hAlt x (mem_of_mem_erase hx)
        have h2 : x ≠ v := ne_of_mem_erase hx
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rw [insert_erase hvA]; exact hAG
    have hLnm := link_nomatch m k r (by omega) hmlt G hG hGM L hL
    have hLsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
      intro e he i j hij hie hje
      obtain ⟨he2, hlt, hins⟩ := hL e he
      have hjm : (j : ℕ) < m := hlt j hje
      have hiv : i ≠ v := by
        intro h
        have : (i : ℕ) = m := by rw [h]
        have : (i : ℕ) < j := hij
        omega
      have hjv : j ≠ v := by
        intro h
        have : (j : ℕ) = m := by rw [h]
        omega
      have hvnot : v ∉ e := by
        intro hve
        have := hlt v hve
        simp [hv] at this
      have hA' := hG (insert v e) hins i j hij
        (by rw [mem_insert, not_or]; exact ⟨hiv, hie⟩) (mem_insert_of_mem hje)
      rw [hLdef, mem_image]
      refine ⟨(insert v e ∪ {i}) \ {j}, ?_, ?_⟩
      · rw [hTop, mem_filter, hFm1, mem_filter]
        refine ⟨⟨hA', ?_⟩, ?_⟩
        · intro x hx
          simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hx
          rcases hx.1 with (h | h) | h
          · rw [h]; simp [hv]
          · have := hlt x h; omega
          · rw [h]; have : (i : ℕ) < j := hij; omega
        · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          refine ⟨by simp, ?_⟩
          intro h
          exact hjv h.symm
      · ext x
        simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxv, (h | h) | h, hxj⟩
          · exact absurd h hxv
          · exact ⟨Or.inl h, hxj⟩
          · exact ⟨Or.inr h, hxj⟩
        · rintro ⟨h | h, hxj⟩
          · exact ⟨fun hx => hvnot (hx ▸ h), Or.inl (Or.inr h), hxj⟩
          · exact ⟨fun hx => hiv (h ▸ hx), Or.inr h, hxj⟩
    have hEG := hprev m (by omega) (by omega) L
      (fun e he => ⟨(hL e he).1, (hL e he).2.1⟩) hLsh hLnm
    have p1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ' m r
    have hkr : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have p2 : (m + 1 - (k - 1)).choose (r + 1) =
        (m - (k - 1)).choose r + (m - (k - 1)).choose (r + 1) := by
      rw [show m + 1 - (k - 1) = (m - (k - 1)) + 1 by omega]
      exact Nat.choose_succ_succ' _ r
    omega

/-- support form of the step: the claim for r on [a, n] and the base at m0 give the claim for r+1 -/
theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1)) :
    ∀ m, m0 ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r + 1 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm hmn L hL hLsh hLM
  have := trace_step k r hk a m0 ham hm0 hprev hbase L (fun e he => (hL e he).1) hLM hLsh m hm hmn
  rwa [filter_true_of_mem (fun A hA => (hL A hA).2)] at this

/-- the graph case, unconditionally -/
theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

theorem f_of_support (r k : ℕ) (n : ℕ)
    (hS : ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < n) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (n - (k - 1)).choose r ≤ n.choose r) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Erdos1020.f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    exists_shifted r k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  have key := hS G (fun e he => ⟨hG3 e he, fun x _ => x.isLt⟩)
    (fun A hA i j hij hi hj => shifted_mem G hGs A hA i j hij hi hj) hGM
  rw [hGc, show n - (k - 1) = n - k + 1 by omega] at key
  omega

end Gen

end Support2

/-- For three rows the first point beyond the perfect host suffices at each rank. -/
theorem lift_critical
    (base : ∀ r, 3 ≤ r → Erdos1020.f (3*r+1) r 3 ≤
       (3*r+1).choose r - (3*r+1-2).choose r)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : 3*r < n) :
    Erdos1020.f n r 3 ≤ n.choose r - (n-2).choose r := by
  have aux : ∀ t, 2 ≤ t → ∀ (a m : ℕ), max 8 (3*t+1) ≤ m → m ≤ a →
      ∀ L : Finset (Finset (Fin a)), (∀ E ∈ L, E.card = t ∧ ∀ i ∈ E, (i : ℕ) < m) →
      (∀ E ∈ L, ∀ i j : Fin a, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching 3 → L.card + (m - (3-1)).choose t ≤ m.choose t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro a m hm hma L hL hs hM
      exact Support2.support_two (n := a) 3 (by norm_num) m (by omega) hma L hL hs hM
    | succ t ht ih =>
      intro a m hm hma L hL hs hM
      have hbase : Erdos1020.f (3*(t+1)+1) (t+1) 3 +
          (3*(t+1)+1-(3-1)).choose (t+1) ≤ (3*(t+1)+1).choose (t+1) := by
        have h := base (t+1) (by omega)
        have z : (3*(t+1)+1-2).choose (t+1) ≤ (3*(t+1)+1).choose (t+1) :=
          Nat.choose_le_choose _ (by omega)
        rw [show 3 - 1 = (2 : ℕ) by rfl]
        omega
      exact Support2.support_step (n := a) 3 t (by norm_num) (max 8 (3*t+1))
        (3*(t+1)+1) (by omega) (by omega) (ih a) hbase m (by omega) hma L hL hs hM
  have h := Support2.f_of_support r 3 n
    (fun L hL hs hM => aux r (by omega) n n (by omega) le_rfl L hL hs hM) (by norm_num)
    (by omega)
  rwa [show n - 3 + 1 = n - 2 by omega] at h

/-- Deleting a set with largest label sum preserves closure under shifts. -/
theorem shift_trim {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) (h : m ≤ #F)
    (hs : ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) :
    ∃ G ⊆ F, #G = m ∧
      ∀ E ∈ G, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k generalizing F with
  | zero => exact ⟨F, Subset.rfl, by omega, hs⟩
  | succ k ih =>
    obtain ⟨A, hA, hmax⟩ := exists_max_image F
      (fun E => ∑ x ∈ E, (x : ℕ)) (card_pos.mp (by omega))
    have mono : ∀ E ∈ F.erase A, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E →
        (E ∪ {i}) \ {j} ∈ F.erase A := by
      intro E hE i j hij hi hj
      have mem := mem_of_mem_erase hE
      refine mem_erase.mpr ⟨?_, hs E mem i j hij hi hj⟩
      intro he
      have l := weight_compress i j E hi hj
      rw [he] at l
      have hx : (∑ x ∈ E, (x : ℕ)) ≤ ∑ x ∈ A, (x : ℕ) := hmax E mem
      omega
    have he : #(F.erase A) = m+k := by
      rw [card_erase_of_mem hA]
      omega
    obtain ⟨G,hG,hc,hg⟩ := ih (F.erase A) mono he
    exact ⟨G, hG.trans (erase_subset _ _), hc, hg⟩

/-- Exact-size normalization. The trimmed shifted family still admits one extra row. -/
theorem from_trimmed {n r : ℕ}
    (step : ∀ F : Finset (Finset (Fin n)), (∀ E ∈ F, #E = r) →
      ¬ F.HasHypergraphMatching 3 →
      (∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
      #F = n.choose r - (n-2).choose r →
      (∃ B, #B = r ∧ B ∉ F ∧ ¬ (insert B F).HasHypergraphMatching 3) → False) :
    Erdos1020.f n r 3 ≤ n.choose r - (n-2).choose r := by
  classical
  apply f_le_forall
  intro H hH hM
  obtain ⟨F,hc,hr,hn,hs⟩ := exists_shifted r 3 H
    (fun E hE => (mem_powersetCard.mp (hH hE)).2) hM
  by_contra! hgt
  rw [← hc] at hgt
  obtain ⟨G,hG,hsize,hshift⟩ := shift_trim _ F hgt.le (shifted_mem F hs)
  have hne : ¬ F ⊆ G := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨B,hB,hBG⟩ := not_subset.mp hne
  apply step G (fun E he => hr E (hG he))
    (fun ⟨M,h1,h2,h3⟩ => hn ⟨M,h1.trans hG,h2,h3⟩) hshift hsize
  exact ⟨B,hr B hB,hBG,fun ⟨M,h1,h2,h3⟩ =>
    hn ⟨M,h1.trans (insert_subset hB hG),h2,h3⟩⟩

/-- Partition the ground into three rows and a spare slot. -/
theorem three_rows (n r : ℕ) (hn : n = 3*r+1) :
    ∃ (z : Fin n) (P : Fin 3 → Finset (Fin n)), (∀ i, #(P i) = r) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (∀ i, z ∉ P i) ∧
      ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z := by
  let z : Fin n := ⟨3*r, by omega⟩
  let P := fun i : Fin 3 => univ.filter (fun a : Fin n =>
    (i : ℕ)*r ≤ (a : ℕ) ∧ (a : ℕ) < (i : ℕ)*r+r)
  have card : ∀ i, #(P i) = r := by
    intro i
    dsimp only [P]
    have h : (i : ℕ)*r+r ≤ 3*r := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    rw [card_Ico _ _ (by omega) (by omega)]
    omega
  have disj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro x hx hy
    simp only [P, mem_filter] at hx hy
    have gap : ∀ a b : Fin 3, a < b → (a : ℕ)*r+r ≤ (b : ℕ)*r := by
      intro a b lt
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lt
    rcases lt_or_gt_of_ne hij with lt|gt
    · have := gap i j lt
      omega
    · have := gap j i gt
      omega
  have avoid : ∀ i, z ∉ P i := by
    intro i hz
    have h := (mem_filter.mp hz).2.2
    have hu : (i : ℕ)*r+r ≤ 3*r := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    exact (Nat.not_lt.mpr hu) h
  refine ⟨z,P,card,disj,avoid,?_⟩
  intro w
  have union : univ.biUnion P = univ.erase z := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨i,hi⟩ rfl
      exact avoid i hi
    · intro ne
      by_cases h : a.val < r
      · exact ⟨0, by simp [P,h]⟩
      by_cases h' : a.val < r+r
      · exact ⟨1, by simp [P,h',Nat.le_of_not_lt h]⟩
      refine ⟨2, ?_⟩
      have hz : a.val ≠ 3*r := fun h => ne (Fin.ext h)
      norm_num [P]
      omega
  have h := sum_erase_add univ w (mem_univ z)
  rw [← sum_biUnion (show ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint P from
    fun i _ j _ hij => disj i j hij),union]
  exact eq_sub_of_add_eq h

/-- A permutation of the labels preserves the restrictions on the rows. -/
theorem row_matching {n r : ℕ} (hr : 0 < r) (P : Fin 3 → Finset (Fin n))
    (hc : ∀ i, #(P i) = r) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (F : Finset (Finset (Fin n))) (hm : ¬ F.HasHypergraphMatching 3)
    (π : Equiv.Perm (Fin n)) :
    (∑ i, if (P i).map π.toEmbedding ∈ F then (1 : ℝ) else 0) ≤ 2 := by
  classical
  let A := fun i => (P i).map π.toEmbedding
  have hd' : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x hx hx'
    exact disjoint_left.mp (hd i j hij) (mem_map_equiv.mp hx) (mem_map_equiv.mp hx')
  have miss : ∃ i, A i ∉ F := by
    by_contra! hall
    have inj : Function.Injective A := by
      intro i j eq
      by_contra ne
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(A i) by simp [A,hc,hr])
      exact disjoint_left.mp (hd' i j ne) ha (eq ▸ ha)
    apply hm
    refine ⟨univ.image A, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hall i
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · intro x hx y hy hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hd' i j (fun eq => hne (congrArg A eq))
  obtain ⟨i,hi⟩ := miss
  change (∑ j, if A j ∈ F then (1 : ℝ) else 0) ≤ 2
  rw [← sum_erase_add _ _ (mem_univ i), if_neg hi, add_zero]
  calc
    _ ≤ ∑ _j ∈ (univ.erase i), (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      split <;> norm_num
    _ = 2 := by simp [card_erase_of_mem]

/-- Under the exchange the row of an earlier representative can only lose its hit. -/
theorem swap_hit {n : ℕ} (F : Finset (Finset (Fin n)))
    (hs : ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F)
    (A : Finset (Fin n)) (a z : Fin n) (ha : a ∈ A) (hz : z ∉ A)
    (π : Equiv.Perm (Fin n)) (h : π a < π z) :
    (if A.map (π * Equiv.swap a z).toEmbedding ∈ F then (1 : ℝ) else 0) ≤
    (if A.map π.toEmbedding ∈ F then (1 : ℝ) else 0) := by
  let τ := π * Equiv.swap a z
  have e : ∀ i, π i ∈ A.map τ.toEmbedding ↔ Equiv.swap a z i ∈ A := by
    intro i
    rw [mem_map_equiv]
    have eq : τ.symm (π i) = Equiv.swap a z i := by
      rw [Equiv.symm_apply_eq]
      simp [τ]
    rw [eq]
  have x : π a ∉ A.map τ.toEmbedding := by rw [e, Equiv.swap_apply_left]; exact hz
  have y : π z ∈ A.map τ.toEmbedding := by rw [e, Equiv.swap_apply_right]; exact ha
  have ex : (A.map τ.toEmbedding ∪ {π a}) \ {π z} = A.map π.toEmbedding := by
    ext b
    obtain ⟨i,rfl⟩ := π.surjective b
    simp only [mem_sdiff,mem_union,mem_singleton,e,π.injective.eq_iff,
      mem_map_equiv (f := π),Equiv.symm_apply_apply]
    by_cases hi : i = a
    · subst i
      have han : a ≠ z := ne_of_mem_of_not_mem ha hz
      simp [han,ha]
    by_cases hj : i = z
    · subst i
      simp [hz]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  by_cases hτ : A.map τ.toEmbedding ∈ F
  · have good := hs _ hτ _ _ h x y
    rw [ex] at good
    rw [if_pos good, if_pos hτ]
  · rw [if_neg hτ]
    split <;> norm_num

theorem swap_fixed {n : ℕ} (A : Finset (Fin n)) (a z : Fin n)
    (ha : a ∉ A) (hz : z ∉ A) (π : Equiv.Perm (Fin n)) :
    A.map (π * Equiv.swap a z).toEmbedding = A.map π.toEmbedding := by
  have eq : ∀ i ∈ A, (π * Equiv.swap a z) i = π i := fun i hi => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hi ha) (ne_of_mem_of_not_mem hi hz)]
  ext j
  simp only [mem_map,Equiv.coe_toEmbedding]
  exact exists_congr fun i => and_congr_right fun hi => by rw [eq i hi]

/-- Averaging a function over a permutation and its switched partner. -/
theorem average_swap {n : ℕ} (a z : Fin n) (hne : a ≠ z)
    (W : Equiv.Perm (Fin n) → ℝ)
    (ordered : ∀ π : Equiv.Perm (Fin n), π a < π z →
      0 ≤ W π + W (π * Equiv.swap a z)) : 0 ≤ ∑ π, W π := by
  have pos : ∀ π : Equiv.Perm (Fin n), 0 ≤ W π + W (π * Equiv.swap a z) := by
    intro π
    rcases lt_or_gt_of_ne (π.injective.ne hne) with h|h
    · exact ordered π h
    · have v := ordered (π * Equiv.swap a z) (by simpa)
      have pair : π * Equiv.swap a z * Equiv.swap a z = π := by ext; simp
      rw [pair,add_comm] at v
      exact v
  have h := sum_nonneg (s := univ) (fun π _ => pos π)
  rw [sum_add_distrib] at h
  have h' : ∑ π : Equiv.Perm (Fin n), W (π * Equiv.swap a z) = ∑ π, W π :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap a z)) W
  rw [h'] at h
  linarith

/-- The one-sided exchange condition is enough for the sum over all labels. -/
theorem exchange_positive {r n : ℕ} (hr : 0 < r)
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hc : ∀ i, #(P i) = r) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hz : ∀ i, z ∉ P i)
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (F : Finset (Finset (Fin n))) (hm : ¬ F.HasHypergraphMatching 3)
    (hs : ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F)
    (l : Fin n → ℝ) (hl : ∑ i, l i = 0)
    (q x : Equiv.Perm (Fin n) → Fin 3 → ℝ)
    (hq : ∀ π i, q π i = if (P i).map π.toEmbedding ∈ F then 1 else 0)
    (hx : ∀ π i, x π i = ∑ a ∈ P i, l (π a))
    (J : Fin n → Fin n → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hJ : ∀ i j, i < j → ∀ k (q x a b : (Fin 3 → ℝ)),
    (∀ z, q z ∈ ({0,1} : Set ℝ) ∧ a z ∈ ({0,1} : Set ℝ)) →
    (∑ z, q z) ≤ 2 → (∑ z, x z) = -l j → (∑ z, b z) = -l i →
    a k ≤ q k → (∀ z, z ≠ k → q z = a z ∧ x z = b z) →
    0 ≤ J i j k q x + J j i k a b) :
    0 ≤ ∑ k, ∑ a ∈ P k, ∑ π : Equiv.Perm (Fin n), J (π a) (π z) k (q π) (x π) := by
  have X : ∀ π : Equiv.Perm (Fin n), (∑ k, x π k) = -l (π z) := by
    intro π
    simp only [hx]
    rw [hu (fun i => l (π i)), Equiv.sum_comp π l, hl, zero_sub]
  have Q : ∀ π i, q π i ∈ ({0,1} : Set ℝ) := by
    intro π i
    rw [hq]
    split <;> simp
  apply sum_nonneg
  intro k _
  apply sum_nonneg
  intro a ha
  apply average_swap a z (ne_of_mem_of_not_mem ha (hz k))
  intro π lt
  let ρ := π * Equiv.swap a z
  have ra : ρ a = π z := by simp [ρ]
  have rz : ρ z = π a := by simp [ρ]
  change 0 ≤ J (π a) (π z) k (q π) (x π) + J (ρ a) (ρ z) k (q ρ) (x ρ)
  rw [ra,rz]
  apply hJ _ _ lt k (q π) (x π) (q ρ) (x ρ) (fun i => ⟨Q π i,Q ρ i⟩)
  · simp only [hq]
    exact row_matching hr P hc hd F hm π
  · exact X π
  · rw [X,rz]
  · rw [hq,hq]
    exact swap_hit F hs _ _ _ ha (hz k) π lt
  intro i ne
  have ai : a ∉ P i := fun hi => disjoint_left.mp (hd i k ne) hi ha
  constructor
  · rw [hq,hq,swap_fixed _ a z ai (hz i) π]
  · rw [hx,hx]
    apply sum_congr rfl
    intro b hb
    have hba : b ≠ a := ne_of_mem_of_not_mem hb ai
    have hbz : b ≠ z := ne_of_mem_of_not_mem hb (hz i)
    simp [ρ, Equiv.swap_apply_of_ne_of_ne hba hbz]

/-- Interchange the order of the label draw and the representative draw. -/
theorem representatives_comm {n : ℕ} (P : Fin 3 → Finset (Fin n))
    (V : Fin 3 → Fin n → Equiv.Perm (Fin n) → ℝ) :
    (∑ k, ∑ a ∈ P k, ∑ π, V k a π) = ∑ π, ∑ k, ∑ a ∈ P k, V k a π := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A representative and spare give an unbiased sum of any label weights. -/
theorem representative_weight {n : ℕ}
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (π : Equiv.Perm (Fin n)) (t : Fin n → ℝ) :
    (∑ k, ∑ a ∈ P k, (((n : ℝ)-1)*t (π a)+t (π z))) =
      ((n : ℝ)-1) * ∑ i, t i := by
  have h := hu (fun i => ((n : ℝ)-1)*t (π i)+t (π z))
  rw [h, sum_add_distrib, ← mul_sum, Equiv.sum_comp π t, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The centered choice of the active row recovers its total score. -/
theorem representative_score {n r : ℕ} (hp : 0 < n)
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (hc : ∀ i, #(P i) = r) (π : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : ∑ i, l i = 0) (i : Fin 3) :
    (∑ k, ∑ a ∈ P k, (((if k=i then 1 else 0)-(r:ℝ)/n)*(l (π a)-l (π z)))) =
      ∑ a ∈ P i, l (π a) := by
  have h : (∑ k, ∑ a ∈ P k, (l (π a)-l (π z))) = -(n : ℝ)*l (π z) := by
    rw [hu (fun a => l (π a)-l (π z)), sum_sub_distrib, Equiv.sum_comp π l, hl,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have sel : (∑ k, ∑ a ∈ P k, ((if k=i then (1 : ℝ) else 0)*(l (π a)-l (π z)))) =
      (∑ a ∈ P i, l (π a)) - (r:ℝ)*l (π z) := by
    simp_rw [← mul_sum]
    rw [sum_eq_single i]
    · simp [sum_sub_distrib,hc]
    · intro k _ ne
      simp [ne]
    · simp
  simp_rw [sub_mul,sum_sub_distrib]
  rw [sel]
  simp_rw [← mul_sum]
  rw [h]
  have hn : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The correction multiplying each arbitrary row potential sums to zero. -/
theorem representative_cancel {n r : ℕ} (hp : 0 < n)
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (hc : ∀ i, #(P i) = r) (π : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : ∑ i, l i = 0) (β : ℝ)
    (hb : β * (∑ i, l i^2) = 1) (i : Fin 3) (x : ℝ)
    (hx : x = ∑ a ∈ P i, l (π a)) :
    ∑ k, ∑ a ∈ P k,
      ((((n:ℝ)-1)*l (π a)^2 + l (π z)^2)*x -
       ((n:ℝ)-1)*((if k=i then 1 else 0)-(r:ℝ)/n)*(l (π a)-l (π z))/β) = 0 := by
  have hs := representative_score hp z P hu hc π l hl i
  rw [← hx] at hs
  simp_rw [sum_sub_distrib, ← sum_mul]
  rw [representative_weight z P hu π (fun j => l j ^ 2)]
  simp_rw [mul_assoc ((n:ℝ)-1), ← sum_div, ← mul_sum]
  simp_rw [← mul_sum] at hs
  rw [hs]
  have bn : β ≠ 0 := left_ne_zero_of_mul_eq_one hb
  field_simp
  linear_combination (((n : ℝ)-1)*x)*hb

/-- An arbitrary statistic of the partition may be multiplied by a representative
weight. Its total acquires a constant factor. -/
theorem weighted_average {n : ℕ}
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (w : Fin n → ℝ) (T : Equiv.Perm (Fin n) → ℝ) :
    (∑ k, ∑ a ∈ P k, ∑ π : Equiv.Perm (Fin n),
      (((n:ℝ)-1)*w (π a)+w (π z))*T π) =
        (((n:ℝ)-1)*∑ i, w i) * ∑ π, T π := by
  rw [representatives_comm P (fun _ a π => (((n:ℝ)-1)*w (π a)+w (π z))*T π),mul_sum]
  apply sum_congr rfl
  intro π _
  simp_rw [← sum_mul]
  rw [representative_weight z P hu π w]

/-- All terms attached to a single row have nonpositive sum. -/
theorem row_average {n r : ℕ} (hp : 0 < n)
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (hc : ∀ i, #(P i) = r) (l : Fin n → ℝ) (hl : ∑ i, l i = 0)
    (β : ℝ) (hb : β * (∑ i, l i^2) = 1)
    (i : Fin 3) (t u v : Fin n → ℝ)
    (B C E G H X : Equiv.Perm (Fin n) → ℝ)
    (hx : ∀ π, X π = ∑ a ∈ P i, l (π a))
    (b0 : ∑ π, B π = 0) (c0 : ∑ π, C π = 0) (e0 : ∑ π, E π = 0)
    (h0 : ∑ π, H π ≤ 0) :
    ∑ k, ∑ a ∈ P k, ∑ π : Equiv.Perm (Fin n),
      ((((n:ℝ)-1)*l (π a)^2+l (π z)^2)*H π+
       (((n:ℝ)-1)*t (π a)+t (π z))*B π+
       (((n:ℝ)-1)*u (π a)+u (π z))*C π+
       (((n:ℝ)-1)*v (π a)+v (π z))*E π+
       G π*((((n:ℝ)-1)*l (π a)^2+l (π z)^2)*X π-
       ((n:ℝ)-1)*((if k=i then 1 else 0)-(r:ℝ)/n)*(l (π a)-l (π z))/β)) ≤ 0 := by
  have nullpart :
      ∑ k, ∑ a ∈ P k, ∑ π : Equiv.Perm (Fin n),
       G π*((((n:ℝ)-1)*l (π a)^2+l (π z)^2)*X π-
       ((n:ℝ)-1)*((if k=i then 1 else 0)-(r:ℝ)/n)*(l (π a)-l (π z))/β) = 0 := by
    rw [representatives_comm P (fun k a π =>
      G π*((((n:ℝ)-1)*l (π a)^2+l (π z)^2)*X π-
       ((n:ℝ)-1)*((if k=i then 1 else 0)-(r:ℝ)/n)*(l (π a)-l (π z))/β))]
    apply sum_eq_zero
    intro π _
    simp_rw [← mul_sum]
    have h := representative_cancel hp z P hu hc π l hl β hb i (X π) (hx π)
    rw [h,mul_zero]
  simp only [sum_add_distrib]
  rw [nullpart, weighted_average z P hu t B, weighted_average z P hu u C,
    weighted_average z P hu v E, weighted_average z P hu (fun j => l j^2) H,b0,c0,e0]
  simp only [mul_zero, add_zero]
  apply mul_nonpos_of_nonneg_of_nonpos _ h0
  have hn : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hp
  exact mul_nonneg (sub_nonneg.mpr hn) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Sum a strictly negative boundary term and the three nonpositive row terms. -/
theorem combine_rows {n : ℕ} (P : Fin 3 → Finset (Fin n))
    (B : Fin 3 → Fin n → Equiv.Perm (Fin n) → ℝ)
    (U : Fin 3 → Fin n → Equiv.Perm (Fin n) → Fin 3 → ℝ)
    (hb : (∑ k, ∑ a ∈ P k, ∑ π, B k a π) < 0)
    (hu : ∀ i, ∑ k, ∑ a ∈ P k, ∑ π, U k a π i ≤ 0) :
    ∑ k, ∑ a ∈ P k, ∑ π, (B k a π + ∑ i, U k a π i) < 0 := by
  simp only [Fin.sum_univ_three,sum_add_distrib] at hb hu ⊢
  linarith only [hb,hu 0,hu 1,hu 2]

/-- Average the two choices of the row disjoint from the tested one. -/
theorem row_dual {Ω : Type} [Fintype Ω] (q x : Ω → Fin 3 → ℝ)
    (h p : ℝ → ℝ → ℝ) (c M : ℝ)
    (hpair : ∀ i j, i ≠ j → ∑ π, ((2*q π j-2*c*q π i)*h (q π i) (x π i)
      +p (q π i) (x π i)-M) ≤ 0) (i : Fin 3) :
    ∑ π, (((∑ y, q π y)-q π i-2*c*q π i)*h (q π i) (x π i)
      +p (q π i) (x π i)-M) ≤ 0 := by
  obtain ⟨j,k,hij,hik,eq⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧
      ∀ π, (∑ y, q π y) = q π i + q π j + q π k := by
    fin_cases i
    · exact ⟨1,2,by decide,by decide,fun π => Fin.sum_univ_three (q π)⟩
    · exact ⟨0,2,by decide,by decide,fun π => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact ⟨0,1,by decide,by decide,fun π => by rw [Fin.sum_univ_three]; dsimp; ring⟩
  have hab := add_nonpos (hpair i j hij) (hpair i k hik)
  rw [← sum_add_distrib] at hab
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [mul_zero,mul_sum]
  refine le_trans (le_of_eq ?_) hab
  apply sum_congr rfl
  intro π _
  rw [eq π]
  ring

/-- The terms depending on the single-label degrees cancel. The deficit from
the two-label potential is strictly negative. -/
theorem boundary_negative {n r : ℕ} (hr : 0 < r)
    (z : Fin n) (P : Fin 3 → Finset (Fin n)) (hc : ∀ k, #(P k) = r)
    (hz : ∀ k, z ∉ P k) (μ s d : ℝ) (l w : Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (q : Equiv.Perm (Fin n) → Fin 3 → ℝ)
    (cond : ∀ k i, ∑ π : Equiv.Perm (Fin n), w (π i) * (q π k - μ -
       (if i ∈ P k then d else -1/3)*s*l (π i)) = 0)
    (pos : ∀ i j, i ≠ j → 0 < ∑ π : Equiv.Perm (Fin n), D (π i) (π j)) :
    ∑ k, ∑ a ∈ P k, ∑ π : Equiv.Perm (Fin n),
      (w (π a)*(q π k-μ-d*s*l (π a))-w (π z)*(q π k-μ+s*l (π z)/3)-D (π a) (π z)) < 0 := by
  apply sum_neg
  · intro k _
    apply sum_neg
    · intro a ha
      have inrow := cond k a
      have outrow := cond k z
      simp only [if_pos ha] at inrow
      simp only [if_neg (hz k)] at outrow
      have null : ∑ π : Equiv.Perm (Fin n), w (π z)*(q π k-μ+s*l (π z)/3) = 0 := by
        rw [← outrow]
        apply sum_congr rfl
        intro π _
        ring
      rw [sum_sub_distrib, sum_sub_distrib,inrow,null]
      have := pos a z (ne_of_mem_of_not_mem ha (hz k))
      linarith
    · exact card_pos.mp (by rw [hc]; exact hr)
  · exact univ_nonempty

/-- Duality. Any statistic meeting the exchange condition contradicts the
two-row spectral bound and the single-row moment equations. -/
theorem exchange_contradiction {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (z : Fin n) (P : Fin 3 → Finset (Fin n))
    (hc : ∀ i, #(P i) = r) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hz : ∀ i, z ∉ P i)
    (hu : ∀ w : Fin n → ℝ, (∑ i, ∑ a ∈ P i, w a) = (∑ a, w a) - w z)
    (F : Finset (Finset (Fin n))) (hm : ¬ F.HasHypergraphMatching 3)
    (hs : ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F)
    (l : Fin n → ℝ) (hl : ∑ i, l i = 0)
    (μ β d s c M : ℝ) (hb : β * (∑ i, l i^2) = 1)
    (q x : Equiv.Perm (Fin n) → Fin 3 → ℝ)
    (hq : ∀ π i, q π i = if (P i).map π.toEmbedding ∈ F then 1 else 0)
    (hx : ∀ π i, x π i = ∑ a ∈ P i, l (π a))
    (h p : ℝ → ℝ → ℝ) (G : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (w t u v : Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (hdg : ∀ k i, ∑ π : Equiv.Perm (Fin n), w (π i) * (q π k - μ -
       (if i ∈ P k then d else -1/3)*s*l (π i)) = 0)
    (hmom : ∀ i, (∑ π, (q π i - μ)) = 0 ∧ (∑ π, (q π i*x π i - s)) = 0 ∧
        (∑ π, (x π i^2 - 1)) = 0)
    (hpair : ∀ i j, i ≠ j → ∑ π, ((2*q π j-2*c*q π i)*h (q π i) (x π i)
         +p (q π i) (x π i)-M) ≤ 0)
    (hdp : ∀ i j, i ≠ j → 0 < ∑ π : Equiv.Perm (Fin n), D (π i) (π j))
    (test :
  let J := fun (i j : Fin n) (k : Fin 3) (q x : (Fin 3 → ℝ)) =>
        let A := ((n:ℝ)-1)*l i^2+l j^2
        w i*(q k-μ-d*s*l i)-w j*(q k-μ+s*l j/3)-D i j+
        ∑ z, (A*(((∑ y, q y)-q z-2*c*q z)*h (q z) (x z)+p (q z) (x z)-M)+
          (((n:ℝ)-1)*t i+t j)*(q z-μ)+(((n:ℝ)-1)*u i+u j)*(q z*x z-s)+
          (((n:ℝ)-1)*v i+v j)*(x z^2-1)+
          G q x z*(A*x z-((n:ℝ)-1)*((if k=z then 1 else 0)-(r:ℝ)/(n:ℝ))*(l i-l j)/β))
      ∀ i j, i < j → ∀ k (q x a b : (Fin 3 → ℝ)),
        (∀ z, q z ∈ ({0,1} : Set ℝ) ∧ a z ∈ ({0,1} : Set ℝ)) →
        (∑ z, q z) ≤ 2 → (∑ z, x z) = -l j → (∑ z, b z) = -l i →
        a k ≤ q k → (∀ z, z ≠ k → q z = a z ∧ x z = b z) →
        0 ≤ J i j k q x + J j i k a b) : False := by
  let J := fun (i j : Fin n) (k : Fin 3) (q x : (Fin 3 → ℝ)) =>
    let A := ((n:ℝ)-1)*l i^2+l j^2
    w i*(q k-μ-d*s*l i)-w j*(q k-μ+s*l j/3)-D i j+
    ∑ z, (A*(((∑ y, q y)-q z-2*c*q z)*h (q z) (x z)+p (q z) (x z)-M)+
      (((n:ℝ)-1)*t i+t j)*(q z-μ)+(((n:ℝ)-1)*u i+u j)*(q z*x z-s)+
      (((n:ℝ)-1)*v i+v j)*(x z^2-1)+
      G q x z*(A*x z-((n:ℝ)-1)*((if k=z then 1 else 0)-(r:ℝ)/(n:ℝ))*(l i-l j)/β))
  have good : ∀ i j, i < j → ∀ k (q x a b : (Fin 3 → ℝ)),
    (∀ z, q z ∈ ({0,1} : Set ℝ) ∧ a z ∈ ({0,1} : Set ℝ)) →
    (∑ z, q z) ≤ 2 → (∑ z, x z) = -l j → (∑ z, b z) = -l i →
    a k ≤ q k → (∀ z, z ≠ k → q z = a z ∧ x z = b z) →
    0 ≤ J i j k q x + J j i k a b := test
  have nonneg := exchange_positive hr z P hc hd hz hu F hm hs l hl q x hq hx J good
  apply (not_lt_of_ge nonneg)
  let B := fun k a (π : Equiv.Perm (Fin n)) =>
    w (π a)*(q π k-μ-d*s*l (π a))-w (π z)*(q π k-μ+s*l (π z)/3)-D (π a) (π z)
  let U := fun k a (π : Equiv.Perm (Fin n)) i =>
    let A := ((n:ℝ)-1)*l (π a)^2+l (π z)^2
    A*(((∑ y, q π y)-q π i-2*c*q π i)*h (q π i) (x π i)+p (q π i) (x π i)-M)+
      (((n:ℝ)-1)*t (π a)+t (π z))*(q π i-μ)+(((n:ℝ)-1)*u (π a)+u (π z))*(q π i*x π i-s)+
      (((n:ℝ)-1)*v (π a)+v (π z))*(x π i^2-1)+
      G (q π) (x π) i*(A*x π i-((n:ℝ)-1)*((if k=i then 1 else 0)-(r:ℝ)/n)*
        (l (π a)-l (π z))/β)
  apply combine_rows P B U (boundary_negative hr z P hc hz μ s d l w D q hdg hdp)
  intro i
  obtain ⟨e1,e2,e3⟩ := hmom i
  exact row_average hn z P hu hc l hl β hb i t u v
    (fun π => q π i-μ) (fun π => q π i*x π i-s) (fun π => x π i^2-1)
    (fun π => G (q π) (x π) i)
    (fun π => ((∑ y, q π y)-q π i-2*c*q π i)*h (q π i) (x π i)+p (q π i) (x π i)-M)
    (fun π => x π i) (fun π => hx π i) e1 e2 e3 (row_dual q x h p c M hpair i)

/-- The reduction in fact gives the whole range above the perfect host. -/
theorem all_three (degrees : H1) (spectrum : H2) (sep : H3)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : 3*r < n) :
    Erdos1020.f n r 3 ≤ n.choose r - (n-2).choose r := by
  apply lift_critical _ r hr n hn
  intro k hk
  apply from_trimmed
  intro F hF hM hs hsize hext
  let N := 3*k+1
  obtain ⟨s,l,hp,hs2,hs0,hlm,hnorm,hmax,hpair,hzero,hdeg,hmom⟩ :=
    degrees k N hk rfl F hF hM hs hsize hext
  obtain ⟨h,p,G,w,t,u,v,D,hmin,hpos,hJ⟩ :=
    sep k N hk rfl s l hp hs2 hs0 hlm hnorm hmax hpair hzero
  have spectral := spectrum k N hk rfl F hF hM s l hzero hnorm hdeg h p hmin
  obtain ⟨z,P,hc,hd,hz,hu⟩ := three_rows N k rfl
  let q := fun (π : Equiv.Perm (Fin N)) (i : Fin 3) =>
    if (P i).map π.toEmbedding ∈ F then (1:ℝ) else 0
  let x := fun (π : Equiv.Perm (Fin N)) (i : Fin 3) => ∑ a ∈ P i, l (π a)
  let m : ℝ := k
  let b := m/(2*m+1)
  let e := (m-1)/(4*m+2)
  let g := e*(m-2)/(2*m-1)
  let c := (e-g)/2
  let a := (e+g)/2
  let μ := (5*m+1)/(3*N)
  let β := (2*m+1)/(3*N)
  let d := (2*m+1)/(3*m)
  let M := ((1-c)^2-a^2)*μ^2+((b+c)^2-a^2)*s^2+a^2*μ
  exact exchange_contradiction (by omega : 0 < k) (by dsimp [N]; omega : 0 < N)
    z P hc hd hz hu F hM hs l hzero μ β d s c M hnorm q x
    (fun _ _ => rfl) (fun _ _ => rfl) h p G w t u v D
    (fun j i => hdeg (P j) (hc j) i w) (fun i => hmom (P i) (hc i))
    (fun i j ne => spectral (P i) (P j) (hc i) (hc j) (hd i j ne)) hpos hJ

theorem main : H1 → H2 → H3 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d sp sep r hr n hn _
  exact (all_three d sp sep r (by omega) n hn).trans (le_max_right _ _)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
