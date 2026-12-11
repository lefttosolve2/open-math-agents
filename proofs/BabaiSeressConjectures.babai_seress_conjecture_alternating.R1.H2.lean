import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1
import Mathlib

/-!
# Canonical R1.H2: polynomial bounded-support compression

Mechanically bundled from the reviewed local helper modules. The concluding
theorem OMA.solution proves the exact merged support-compression hypothesis.
This is not H1 and is not a proof of the Babai–Seress diameter conjecture.


Environment: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

-- Source module: BabaiNormalizerEscape
/-!
# Saturated-normalizer escape with expanded word cost

Words are actual lists of symmetric generator letters. The core theorem uses an
explicit departure witness; simplicity and finiteness are needed only by the
final wrapper that supplies such a witness.
-/

namespace BabaiNormalizerEscape

variable {G : Type*} [Group G]

/-- An expanded word of at most `N` letters from `S ∪ S⁻¹`. -/
def ShortWord (S : Set G) (g : G) (N : ℕ) : Prop :=
  ∃ l : List G, l.length ≤ N ∧
    (∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) ∧ l.prod = g

namespace ShortWord

theorem mono {S : Set G} {g : G} {M N : ℕ}
    (h : ShortWord S g M) (hMN : M ≤ N) : ShortWord S g N := by
  obtain ⟨l, hl, hS, hg⟩ := h
  exact ⟨l, hl.trans hMN, hS, hg⟩

theorem one (S : Set G) : ShortWord S 1 0 :=
  ⟨[], by simp, by simp, by simp⟩

theorem letter {S : Set G} {g : G} (hg : g ∈ S) : ShortWord S g 1 :=
  ⟨[g], by simp, by simpa using Or.inl hg, by simp⟩

theorem mul {S : Set G} {g h : G} {M N : ℕ}
    (hg : ShortWord S g M) (hh : ShortWord S h N) :
    ShortWord S (g * h) (M + N) := by
  obtain ⟨l, hl, hSl, hgl⟩ := hg
  obtain ⟨k, hk, hSk, hhk⟩ := hh
  refine ⟨l ++ k, by simpa using Nat.add_le_add hl hk, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hSl a ha
    · exact hSk a ha
  · simp [List.prod_append, hgl, hhk]

theorem inv {S : Set G} {g : G} {N : ℕ}
    (hg : ShortWord S g N) : ShortWord S g⁻¹ N := by
  obtain ⟨l, hl, hS, hgl⟩ := hg
  refine ⟨(l.map fun a => a⁻¹).reverse, by simpa using hl, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    simpa only [inv_inv, or_comm] using hS b hb
  · rw [← List.prod_inv_reverse, hgl]

/-- Replace every list letter by a genuine word, expanding all occurrences. -/
theorem list_substitution {S : Set G} (l : List G) (R : ℕ)
    (h : ∀ a ∈ l, ShortWord S a R) :
    ShortWord S l.prod (R * l.length) := by
  induction l with
  | nil => simpa using one S
  | cons a l ih =>
      have ha := h a (by simp)
      have hl := ih (fun b hb => h b (by simp [hb]))
      simpa [Nat.mul_add, Nat.add_comm] using ha.mul hl

end ShortWord

/-- Nat-valued bi-invariant distance laws. Separation is unnecessary for escape.
In particular, an unnormalized Hamming metric can supply this structure. -/
structure BiInvariantDistance (G : Type*) [Group G] where
  dist : G → G → ℕ
  refl : ∀ a, dist a a = 0
  symm : ∀ a b, dist a b = dist b a
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  left : ∀ t a b, dist (t * a) (t * b) = dist a b
  right : ∀ a b t, dist (a * t) (b * t) = dist a b

end BabaiNormalizerEscape

-- Source module: BabaiFiniteAverageDefs
/-!
# Finite permutation averages and labelled lazy words

These definitions keep all energies as explicit finite sums. Labels retain
multiplicity, including the identity labels in a lazy step. Quantitative
mixing statements are proved separately.
-/

namespace BabaiFiniteAverage

variable {X I G : Type*}

noncomputable def total [Fintype X] (f : X → ℝ) : ℝ := by
  classical
  exact ∑ x, f x

noncomputable def squaredMass [Fintype X] (f : X → ℝ) : ℝ := by
  classical
  exact ∑ x, (f x) ^ 2

noncomputable def average [Fintype I] (σ : I → Equiv.Perm X)
    (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact (∑ i, f (σ i x)) / (Fintype.card I : ℝ)

noncomputable def lazyAverage [Fintype I] (σ : I → Equiv.Perm X)
    (f : X → ℝ) (x : X) : ℝ :=
  (f x + average σ f x) / 2

noncomputable def edgeEnergy [Fintype X] [Fintype I]
    (σ : I → Equiv.Perm X) (f : X → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ x, (f x - f (σ i x)) ^ 2

def labelProduct (σ : I → Equiv.Perm X) (l : List I) : Equiv.Perm X :=
  (l.map σ).prod

/-- Actual positive label paths, with an explicit length bound. -/
def ShortPaths (σ : I → Equiv.Perm X) (D : ℕ) : Prop :=
  ∀ x y : X, ∃ l : List I, l.length ≤ D ∧ labelProduct σ l x = y

def signedLetters [Group G] (s : I → G) : I ⊕ I → G :=
  Sum.elim s (fun i => (s i)⁻¹)

def lazyLetter [Group G] (s : I → G) (a : Bool × I) : G :=
  if a.1 then s a.2 else 1

/-- The first sampled letter acts first. The reversed product matches
iteration of the pullback averaging operator. -/
def wordEval [Group G] (s : I → G) {L : ℕ}
    (w : Fin L → Bool × I) : G :=
  (List.ofFn fun j => lazyLetter s (w j)).reverse.prod

noncomputable def wordExpectation [Group G] [Fintype I]
    (s : I → G) (L : ℕ) (F : G → ℝ) : ℝ := by
  classical
  exact (∑ w : Fin L → Bool × I, F (wordEval s w)) /
    (Fintype.card (Fin L → Bool × I) : ℝ)

end BabaiFiniteAverage

-- Source module: BabaiConjugateClosure
/-!
# Logarithmic conjugate-closure depth with expanded words

The dictionary at depth `j` consists of literal conjugates by words of length
at most `j`. Its generated subgroup reaches the normal closure after at most
`Nat.log 2 (Nat.card G)` stages. This controls dictionary depth, not the
intrinsic diameter of the generated subgroup.
-/

namespace BabaiConjugateClosure

open BabaiNormalizerEscape
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Each strict finite subgroup inclusion costs a factor of at least two
in cardinality. -/
theorem twice_card_le_of_lt [Finite G] {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le
  have hcard : Nat.card H < Nat.card K := by
    by_contra! hle
    exact h.ne (Subgroup.eq_of_le_of_card_ge h.le hle)
  have hm2 : 2 ≤ m := by
    have hp : 0 < Nat.card H := Nat.card_pos
    nlinarith
  nlinarith

end BabaiConjugateClosure

-- Source module: BabaiLocalModelDecoder
/-!
# Local finite-model escape

An actual word ball has at least `min |G| (r + 1)` elements. Pigeonholing
this ball in a small model quotient gives a nonidentity short word whose
local model lies in the prescribed normal subgroup. Noncommuting short
conjugates then descend a genuine commutator filtration.

The model map is only multiplicative when all three actual arguments lie
in the stated ball. The final radius is `4^d * (2M + 2J + 2)`, where
`M = |Q/R|` and `J = Nat.log 2 |G|`. No asymptotic bound on `d` is assumed.
-/

namespace BabaiLocalModelDecoder

open BabaiNormalizerEscape
open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q]

/-- Local multiplicativity on the actual expanded-word ball, not a homomorphism
on the ambient group. -/
structure LocalModel (S : Set G) (φ : G → Q) (D : ℕ) : Prop where
  map_one : φ 1 = 1
  map_mul : ∀ g h, ShortWord S g D → ShortWord S h D →
    ShortWord S (g * h) D → φ (g * h) = φ g * φ h

namespace LocalModel

theorem mul {S : Set G} {φ : G → Q} {D A B : ℕ}
    (hφ : LocalModel S φ D) {a b : G}
    (ha : ShortWord S a A) (hb : ShortWord S b B) (hAB : A + B ≤ D) :
    φ (a * b) = φ a * φ b :=
  hφ.map_mul a b (ha.mono (by omega)) (hb.mono (by omega))
    ((ha.mul hb).mono hAB)

theorem inv {S : Set G} {φ : G → Q} {D A : ℕ}
    (hφ : LocalModel S φ D) {a : G} (ha : ShortWord S a A) (hA : A ≤ D) :
    φ a⁻¹ = (φ a)⁻¹ := by
  have h := hφ.map_mul a a⁻¹ (ha.mono hA) (ha.inv.mono hA)
    (by simpa using (ShortWord.one S).mono (Nat.zero_le D))
  rw [mul_inv_cancel, hφ.map_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end LocalModel

/-- Every element of a generated group has an actual expanded word. -/
theorem exists_shortWord (S : Set G) (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ r, ShortWord S g r := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, ShortWord.letter hx⟩
  | one => exact ⟨0, ShortWord.one S⟩
  | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, ha.mul hb⟩
  | inv x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, ha.inv⟩

/-- The finite ball consists of actual group elements, not formal words. -/
noncomputable def wordBall [Fintype G] (S : Set G) (r : ℕ) : Finset G :=
  @Finset.filter G (fun g => ShortWord S g r) (Classical.decPred _) Finset.univ

@[simp] theorem mem_wordBall [Fintype G] (S : Set G) (r : ℕ) (g : G) :
    g ∈ wordBall S r ↔ ShortWord S g r := by
  classical
  simp [wordBall]

end BabaiLocalModelDecoder

-- Source module: BabaiShortActionWords
/-!
# Short transporters and small generating subsets

The suffix-state loop-erasure proof is adapted from
`lefttosolve2/open-math-agents#141248`, diff 1, lines 203–265.
No declaration from that unmerged change is imported. Expanded-word existence
and inversion are supplied by the existing local word API.
-/

namespace BabaiShortActionWords

open BabaiNormalizerEscape BabaiFiniteAverage

variable {G X I : Type*} [Group G]

/-- Erase loops in the actual suffix-action states, retaining original letters. -/
theorem cut_loops_word [Fintype X] (ρ : G →* Equiv.Perm X)
    {S : Set G} (x : X) :
    ∀ n : ℕ, ∀ l : List G, l.length = n →
      (∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) →
      ∃ k : List G, (∀ a ∈ k, a ∈ S ∨ a⁻¹ ∈ S) ∧
        k.length ≤ Fintype.card X ∧ ρ k.prod x = ρ l.prod x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hlen hl
    by_cases hle : n ≤ Fintype.card X
    · exact ⟨l, hl, hlen ▸ hle, rfl⟩
    · have hcard : Fintype.card X < Fintype.card (Fin (l.length + 1)) := by
        rw [Fintype.card_fin, hlen]
        omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (l.length + 1) => ρ (l.drop k.val).prod x) hcard
      have cut : ∀ a b : ℕ, a < b → b ≤ l.length →
          ρ (l.drop a).prod x = ρ (l.drop b).prod x →
          ∃ k : List G, (∀ a ∈ k, a ∈ S ∨ a⁻¹ ∈ S) ∧
            k.length ≤ Fintype.card X ∧ ρ k.prod x = ρ l.prod x := by
        intro a b hab hb he
        let k := l.take a ++ l.drop b
        have hk : ∀ c ∈ k, c ∈ S ∨ c⁻¹ ∈ S := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hl c (List.mem_of_mem_take hc)
          · exact hl c (List.mem_of_mem_drop hc)
        have hshort : k.length < n := by
          dsimp only [k]
          rw [List.length_append, List.length_take, List.length_drop, hlen]
          rw [min_eq_left (show a ≤ n by omega)]
          omega
        have hact : ρ k.prod x = ρ l.prod x := by
          dsimp only [k]
          rw [List.prod_append, map_mul, Equiv.Perm.mul_apply, ← he,
            ← Equiv.Perm.mul_apply, ← map_mul, ← List.prod_append,
            List.take_append_drop]
        obtain ⟨k', hk', hlen', hact'⟩ := ih k.length hshort k rfl hk
        exact ⟨k', hk', hlen', hact'.trans hact⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact cut i j hlt (Nat.le_of_lt_succ j.isLt) heq
      · exact cut j i hgt (Nat.le_of_lt_succ i.isLt) heq.symm

/-- Every target in a finite orbit has an expanded transporter of length at most
the number of states, independently of the size of the acting group. -/
theorem orbit_word_length_le_card [Fintype X] (ρ : G →* Equiv.Perm X)
    {S : Set G} (hS : Subgroup.closure S = ⊤) (x : X) (g : G) :
    ∃ l : List G, (∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) ∧
      l.length ≤ Fintype.card X ∧ ρ l.prod x = ρ g x := by
  obtain ⟨_, l, _, hl, hp⟩ := BabaiLocalModelDecoder.exists_shortWord S hS g
  obtain ⟨k, hk, hlen, hact⟩ := cut_loops_word ρ x l.length l rfl hl
  exact ⟨k, hk, hlen, hp ▸ hact⟩

theorem transitive_short_transporter [Fintype X] (ρ : G →* Equiv.Perm X)
    {S : Set G} (hS : Subgroup.closure S = ⊤)
    (htrans : ∀ x y : X, ∃ g : G, ρ g x = y) (x y : X) :
    ∃ g : G, ShortWord S g (Fintype.card X) ∧ ρ g x = y := by
  obtain ⟨g, hg⟩ := htrans x y
  obtain ⟨l, hl, hlen, hact⟩ := orbit_word_length_le_card ρ hS x g
  exact ⟨l.prod, ⟨l, hlen, hl, rfl⟩, hact.trans hg⟩

/-- Every symmetric original letter has a signed label; labels are not
deduplicated, so repeated generators remain available. -/
theorem exists_signed_label (s : I → G) {a : G}
    (ha : a ∈ Set.range s ∨ a⁻¹ ∈ Set.range s) :
    ∃ i : I ⊕ I, signedLetters s i = a := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr i, by simp [signedLetters, hi]⟩

theorem signedLetters_shortPaths [Fintype X] (ρ : G →* Equiv.Perm X)
    (s : I → G) (hS : Subgroup.closure (Set.range s) = ⊤)
    (htrans : ∀ x y : X, ∃ g : G, ρ g x = y) :
    ShortPaths (fun a => ρ (signedLetters s a)) (Fintype.card X) := by
  classical
  intro x y
  obtain ⟨g, ⟨l, hlen, hl, hp⟩, hg⟩ :=
    transitive_short_transporter ρ hS htrans x y
  have hlabel : ∀ a : {a // a ∈ l}, ∃ i, signedLetters s i = a.val :=
    fun a => exists_signed_label s (hl a.val a.property)
  choose f hf using hlabel
  refine ⟨l.attach.map f, by simpa using hlen, ?_⟩
  have hm : (l.attach.map f).map (fun a => ρ (signedLetters s a)) =
      l.map ρ := by
    rw [List.map_map]
    calc
      l.attach.map (fun a => ρ (signedLetters s (f a))) =
          l.attach.map (fun a => ρ a.val) := by
            apply List.map_congr_left
            intro a _
            rw [hf a]
      _ = l.map ρ := by simp
  change ((l.attach.map f).map (fun a => ρ (signedLetters s a))).prod x = y
  rw [hm, ← map_list_prod, hp]
  exact hg

/-- An irredundant finite set costs a factor of two per retained generator. -/
theorem pow_card_le_card_closure [Finite G] [DecidableEq G] (T : Finset G)
    (hT : ∀ a ∈ T, a ∉ Subgroup.closure (↑(T.erase a) : Set G)) :
    2 ^ T.card ≤ Nat.card (Subgroup.closure (↑T : Set G)) := by
  classical
  have grow : ∀ A : Finset G, A ⊆ T →
      2 ^ A.card ≤ Nat.card (Subgroup.closure (↑A : Set G)) := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simp
    | @insert a A ha ih =>
        intro hsub
        have hAT : A ⊆ T := fun b hb => hsub (Finset.mem_insert_of_mem hb)
        have haT : a ∈ T := hsub (Finset.mem_insert_self _ _)
        have hnot : a ∉ Subgroup.closure (↑A : Set G) := by
          intro ham
          apply hT a haT
          have hAE : (↑A : Set G) ⊆ (↑(T.erase a) : Set G) := by
            intro b hb
            exact Finset.mem_erase.mpr ⟨by intro h; subst b; exact ha hb, hAT hb⟩
          exact Subgroup.closure_mono hAE ham
        have hlt : Subgroup.closure (↑A : Set G) <
            Subgroup.closure (↑(insert a A) : Set G) := by
          refine lt_of_le_of_ne (Subgroup.closure_mono (by intro b hb; simp [hb])) ?_
          intro heq
          apply hnot
          rw [heq]
          exact Subgroup.subset_closure (by simp)
        have hd := BabaiConjugateClosure.twice_card_le_of_lt hlt
        rw [Finset.card_insert_of_notMem ha, pow_succ]
        exact (Nat.mul_le_mul_right 2 (ih hAT)).trans (by simpa [Nat.mul_comm] using hd)
  exact grow T (fun _ h => h)

/-- Every generating set of a finite nontrivial group contains a nonempty
generating finite subset of size at most `log₂ |G|`. The subset relation is
not asserted strict: an already irredundant generating set may be retained. -/
theorem exists_small_generating_subset [Finite G] [Nontrivial G]
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    ∃ T : Finset G, (↑T : Set G) ⊆ S ∧
      Subgroup.closure (↑T : Set G) = ⊤ ∧ T.Nonempty ∧
      T.card ≤ Nat.log2 (Nat.card G) := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨T, hT⟩ := exists_minimal_of_wellFoundedLT
    (fun T : Finset G => (↑T : Set G) ⊆ S ∧ Subgroup.closure (↑T : Set G) = ⊤)
    ⟨S.toFinset, by simp, by simpa using hS⟩
  have hirr : ∀ a ∈ T, a ∉ Subgroup.closure (↑(T.erase a) : Set G) := by
    intro a ha ham
    have hgen : Subgroup.closure (↑(T.erase a) : Set G) = ⊤ := by
      apply top_le_iff.mp
      rw [← hT.prop.2]
      apply (Subgroup.closure_le _).mpr
      intro b hb
      by_cases hba : b = a
      · simpa [hba] using ham
      · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hba, hb⟩)
    have hle := hT.le_of_le ⟨fun b hb => hT.prop.1 (Finset.mem_of_mem_erase hb), hgen⟩
      (Finset.erase_subset a T)
    exact Finset.notMem_erase a T (hle ha)
  have hp := (pow_card_le_card_closure T hirr).trans
    (Subgroup.card_le_card_group _)
  refine ⟨T, hT.prop.1, hT.prop.2, ?_, ?_⟩
  · by_contra hn
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hbot : (⊥ : Subgroup G) = ⊤ := by simpa [he] using hT.prop.2
    exact bot_ne_top hbot
  · rw [Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide) (Nat.card_pos.ne')).mpr hp

theorem alternating_card_le_two_pow_sq (n : ℕ) :
    Nat.card (alternatingGroup (Fin n)) ≤ 2 ^ (n ^ 2) := by
  have hpow : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega
  calc
    Nat.card (alternatingGroup (Fin n)) ≤ Nat.card (Equiv.Perm (Fin n)) :=
      Subgroup.card_le_card_group _
    _ = n.factorial := by simp [Fintype.card_perm]
    _ ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left hpow n
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, pow_two]

theorem alternating_generators_card_le_sq {n : ℕ} (hn : 6 ≤ n)
    (S : Set (alternatingGroup (Fin n))) (hS : Subgroup.closure S = ⊤) :
    ∃ T : Finset (alternatingGroup (Fin n)),
      (↑T : Set (alternatingGroup (Fin n))) ⊆ S ∧
      Subgroup.closure (↑T : Set (alternatingGroup (Fin n))) = ⊤ ∧
      T.Nonempty ∧ T.card ≤ n ^ 2 := by
  have hthree : 3 ≤ Nat.card (Fin n) := by simp; omega
  let _ : Nontrivial (alternatingGroup (Fin n)) :=
    alternatingGroup.nontrivial_of_three_le_card hthree
  obtain ⟨T, hsub, hgen, hne, hcard⟩ := exists_small_generating_subset S hS
  refine ⟨T, hsub, hgen, hne, hcard.trans ?_⟩
  rw [Nat.log2_eq_log_two]
  calc
    Nat.log 2 (Nat.card (alternatingGroup (Fin n))) ≤ Nat.log 2 (2 ^ (n ^ 2)) :=
      Nat.log_mono_right (alternating_card_le_two_pow_sq n)
    _ = n ^ 2 := Nat.log_pow (by decide) _

end BabaiShortActionWords

-- Source module: BabaiFiniteAverage
namespace BabaiFiniteAverage

open Finset

variable {X I : Type*} [Fintype X] [Fintype I]

theorem squaredMass_nonneg (f : X → ℝ) : 0 ≤ squaredMass f := by
  classical
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem coordinate_sq_le_squaredMass (f : X → ℝ) (x : X) :
    (f x) ^ 2 ≤ squaredMass f := by
  classical
  exact single_le_sum (fun z _ => sq_nonneg (f z)) (mem_univ x)

variable [Nonempty I]

theorem total_average (σ : I → Equiv.Perm X) (f : X → ℝ) :
    total (average σ f) = total f := by
  classical
  unfold total average
  rw [← sum_div, sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem total_lazyAverage (σ : I → Equiv.Perm X) (f : X → ℝ) :
    total (lazyAverage σ f) = total f := by
  classical
  change (∑ x, (f x + average σ f x) / 2) = total f
  rw [← sum_div, sum_add_distrib]
  change (total f + total (average σ f)) / 2 = total f
  rw [total_average]
  ring

theorem sum_perm_sq (e : Equiv.Perm X) (f : X → ℝ) :
    (∑ x, (f (e x)) ^ 2) = squaredMass f := by
  classical
  exact Equiv.sum_comp e (fun x => (f x) ^ 2)

theorem average_squaredMass_le (σ : I → Equiv.Perm X) (f : X → ℝ) :
    squaredMass (average σ f) ≤ squaredMass f := by
  classical
  calc
    squaredMass (average σ f) ≤
        ∑ x, (∑ i, (f (σ i x)) ^ 2) / (Fintype.card I : ℝ) := by
      apply sum_le_sum
      intro x _
      simpa only [card_univ, average] using
        (sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := fun i => f (σ i x)))
    _ = squaredMass f := by
      rw [← sum_div, sum_comm]
      simp only [sum_perm_sq, sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (by positivity)

omit [Nonempty I] in
theorem edgeEnergy_nonneg (σ : I → Equiv.Perm X) (f : X → ℝ) :
    0 ≤ edgeEnergy σ f := by
  classical
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem edgeEnergy_identity (σ : I → Equiv.Perm X) (f : X → ℝ) :
    edgeEnergy σ f =
      2 * (Fintype.card I : ℝ) *
        (squaredMass f - ∑ x, f x * average σ f x) := by
  classical
  have hm : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have cross : (∑ i, ∑ x, f x * f (σ i x)) =
      (Fintype.card I : ℝ) * ∑ x, f x * average σ f x := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x _
    unfold average
    rw [← mul_sum]
    field_simp
  unfold edgeEnergy
  simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum]
  simp_rw [sum_perm_sq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [cross]
  unfold squaredMass
  ring

theorem lazyAverage_dissipation (σ : I → Equiv.Perm X) (f : X → ℝ) :
    squaredMass (lazyAverage σ f) ≤
      squaredMass f - edgeEnergy σ f / (4 * (Fintype.card I : ℝ)) := by
  classical
  have expand : squaredMass (lazyAverage σ f) =
      (squaredMass f + 2 * (∑ x, f x * average σ f x) +
        squaredMass (average σ f)) / 4 := by
    unfold squaredMass lazyAverage
    simp_rw [div_pow, add_sq]
    rw [← sum_div, sum_add_distrib, sum_add_distrib]
    simp only [mul_assoc, ← mul_sum]
    norm_num
  rw [expand, edgeEnergy_identity]
  have hm : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hc := average_squaredMass_le σ f
  field_simp
  nlinarith

omit [Nonempty I] in
theorem edge_sq_le_energy (σ : I → Equiv.Perm X) (f : X → ℝ) (i : I) (x : X) :
    (f x - f (σ i x)) ^ 2 ≤ edgeEnergy σ f := by
  classical
  exact (single_le_sum (fun z _ => sq_nonneg (f z - f (σ i z))) (mem_univ x)).trans
    (single_le_sum (fun j _ => sum_nonneg fun z _ => sq_nonneg (f z - f (σ j z)))
      (mem_univ i))

omit [Nonempty I] in
theorem edge_abs_le_sqrt_energy (σ : I → Equiv.Perm X) (f : X → ℝ)
    (i : I) (x : X) :
    |f x - f (σ i x)| ≤ Real.sqrt (edgeEnergy σ f) := by
  exact Real.abs_le_sqrt (edge_sq_le_energy σ f i x)

omit [Nonempty I] in
theorem path_abs_le_length (σ : I → Equiv.Perm X) (f : X → ℝ) (l : List I) (x : X) :
    |f x - f (labelProduct σ l x)| ≤
      (l.length : ℝ) * Real.sqrt (edgeEnergy σ f) := by
  induction l with
  | nil => simp [labelProduct]
  | cons i l ih =>
    have ht := abs_sub_le (f x) (f (labelProduct σ l x))
      (f (σ i (labelProduct σ l x)))
    have he := edge_abs_le_sqrt_energy σ f i (labelProduct σ l x)
    simp only [labelProduct, List.map_cons, List.prod_cons, Equiv.Perm.coe_mul,
      Function.comp_apply] at *
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

omit [Nonempty I] in
theorem pair_sq_le_energy (σ : I → Equiv.Perm X)
    (hpath : ShortPaths σ (Fintype.card X)) (f : X → ℝ) (x y : X) :
    (f x - f y) ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 * edgeEnergy σ f := by
  obtain ⟨l, hl, hxy⟩ := hpath x y
  have hp := path_abs_le_length σ f l x
  rw [hxy] at hp
  have hb : |f x - f y| ≤ (Fintype.card X : ℝ) * Real.sqrt (edgeEnergy σ f) :=
    hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.sqrt_nonneg _))
  have hs := Real.sq_sqrt (edgeEnergy_nonneg σ f)
  have hh' := mul_self_le_mul_self (abs_nonneg (f x - f y)) hb
  simp only [← sq] at hh'
  rw [sq_abs, mul_pow, hs] at hh'
  exact hh'

variable [Nonempty X]

omit [Nonempty I] in
theorem poincare_squaredMass (σ : I → Equiv.Perm X)
    (hpath : ShortPaths σ (Fintype.card X)) (f : X → ℝ) (hf : total f = 0) :
    squaredMass f ≤ (Fintype.card X : ℝ) ^ 3 * edgeEnergy σ f := by
  classical
  have hn : (Fintype.card X : ℝ) > 0 := by positivity
  have point (x : X) : (f x) ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 * edgeEnergy σ f := by
    have hid : (∑ y, (f x - f y)) / (Fintype.card X : ℝ) = f x := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change ((Fintype.card X : ℝ) * f x - total f) / _ = _
      rw [hf, sub_zero, mul_div_cancel_left₀ _ (ne_of_gt hn)]
    have hj : ((∑ y, (f x - f y)) / (Fintype.card X : ℝ)) ^ 2 ≤
        (∑ y, (f x - f y) ^ 2) / (Fintype.card X : ℝ) :=
      by simpa only [card_univ] using
        (sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := fun y => f x - f y))
    rw [hid] at hj
    apply hj.trans
    apply (div_le_iff₀ hn).mpr
    calc
      ∑ y, (f x - f y) ^ 2 ≤
          ∑ _y : X, (Fintype.card X : ℝ) ^ 2 * edgeEnergy σ f :=
        sum_le_sum fun y _ => pair_sq_le_energy σ hpath f x y
      _ = _ := by simp; ring
  calc
    squaredMass f ≤ ∑ _x : X, (Fintype.card X : ℝ) ^ 2 * edgeEnergy σ f :=
      sum_le_sum fun x _ => point x
    _ = _ := by simp; ring

theorem lazyAverage_contract_zero (σ : I → Equiv.Perm X)
    (hpath : ShortPaths σ (Fintype.card X)) (f : X → ℝ) (hf : total f = 0) :
    squaredMass (lazyAverage σ f) ≤
      (1 - 1 / (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3)) *
        squaredMass f := by
  have hp := poincare_squaredMass σ hpath f hf
  have hd := lazyAverage_dissipation σ f
  have hq := edgeEnergy_nonneg σ f
  have hm : (Fintype.card I : ℝ) > 0 := by positivity
  have hn : (Fintype.card X : ℝ) > 0 := by positivity
  have hbound : squaredMass f /
      (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3) ≤
      edgeEnergy σ f / (4 * (Fintype.card I : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ 4 * (Fintype.card I : ℝ) by positivity)
    have hnon : 0 ≤ (Fintype.card X : ℝ) ^ 3 * edgeEnergy σ f *
        (4 * (Fintype.card I : ℝ)) := by positivity
    nlinarith
  have heq : (1 - 1 / (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3)) *
      squaredMass f = squaredMass f - squaredMass f /
      (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3) := by ring
  rw [heq]
  linarith

omit [Nonempty X] in
theorem total_iterate_lazyAverage (σ : I → Equiv.Perm X) (f : X → ℝ) (L : ℕ) :
    total ((lazyAverage σ)^[L] f) = total f := by
  induction L with
  | zero => rfl
  | succ L ih => rw [Function.iterate_succ_apply', total_lazyAverage, ih]

theorem iterate_squaredMass_bound (σ : I → Equiv.Perm X)
    (hpath : ShortPaths σ (Fintype.card X)) (f : X → ℝ) (hf : total f = 0) (L : ℕ) :
    (1 + (L : ℝ) /
      (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3)) *
      squaredMass ((lazyAverage σ)^[L] f) ≤ squaredMass f := by
  let d : ℝ := 8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3
  have hd : 0 < d := by dsimp [d]; positivity
  change (1 + (L : ℝ) / d) * _ ≤ _
  induction L with
  | zero => simp
  | succ L ih =>
    have hc := lazyAverage_contract_zero σ hpath ((lazyAverage σ)^[L] f)
      (by rw [total_iterate_lazyAverage, hf])
    change squaredMass (lazyAverage σ ((lazyAverage σ)^[L] f)) ≤
      (1 - 1 / d) * squaredMass ((lazyAverage σ)^[L] f) at hc
    rw [Function.iterate_succ_apply']
    push_cast
    have hn := squaredMass_nonneg ((lazyAverage σ)^[L] f)
    have hfac : (1 + ((L : ℝ) + 1) / d) * (1 - 1 / d) ≤ 1 + (L : ℝ) / d := by
      have hL : (0 : ℝ) ≤ L := by positivity
      field_simp
      nlinarith
    calc
      (1 + ((L : ℝ) + 1) / d) *
          squaredMass (lazyAverage σ ((lazyAverage σ)^[L] f)) ≤
          ((1 + ((L : ℝ) + 1) / d) * (1 - 1 / d)) *
            squaredMass ((lazyAverage σ)^[L] f) := by
        exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
      _ ≤ (1 + (L : ℝ) / d) * squaredMass ((lazyAverage σ)^[L] f) :=
        mul_le_mul_of_nonneg_right hfac hn
      _ ≤ squaredMass f := ih

omit [Fintype X] [Nonempty X] in
theorem lazyAverage_sub_const (σ : I → Equiv.Perm X) (f : X → ℝ) (c : ℝ) :
    lazyAverage σ (fun x => f x - c) = fun x => lazyAverage σ f x - c := by
  classical
  funext x
  unfold lazyAverage average
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hm : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp
  ring

omit [Fintype X] [Nonempty X] in
theorem iterate_lazyAverage_sub_const (σ : I → Equiv.Perm X)
    (f : X → ℝ) (c : ℝ) (L : ℕ) :
    (lazyAverage σ)^[L] (fun x => f x - c) =
      fun x => ((lazyAverage σ)^[L] f) x - c := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      lazyAverage_sub_const]

variable [DecidableEq X]

theorem centered_point_total (y : X) :
    total (fun z => (if z = y then 1 else 0 : ℝ) - (Fintype.card X : ℝ)⁻¹) = 0 := by
  classical
  unfold total
  rw [sum_sub_distrib]
  simp [ne_of_gt (show (0 : ℝ) < Fintype.card X by positivity)]

theorem centered_point_squaredMass (y : X) :
    squaredMass (fun z => (if z = y then 1 else 0 : ℝ) -
      (Fintype.card X : ℝ)⁻¹) ≤ 1 := by
  classical
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have expand : squaredMass (fun z => (if z = y then 1 else 0 : ℝ) -
      (Fintype.card X : ℝ)⁻¹) = 1 - (Fintype.card X : ℝ)⁻¹ := by
    unfold squaredMass
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
    simp
    field_simp
    ring
  rw [expand]
  have : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := by positivity
  linarith

theorem iterate_point_mass_bound (σ : I → Equiv.Perm X)
    (hpath : ShortPaths σ (Fintype.card X)) (L : ℕ) (x y : X) :
    (1 + (L : ℝ) / (8 * (Fintype.card I : ℝ) * (Fintype.card X : ℝ) ^ 3)) *
      (((lazyAverage σ)^[L] (fun z => if z = y then 1 else 0)) x -
        (Fintype.card X : ℝ)⁻¹) ^ 2 ≤ 1 := by
  classical
  have hb := iterate_squaredMass_bound σ hpath
    (fun z => (if z = y then 1 else 0 : ℝ) - (Fintype.card X : ℝ)⁻¹)
    (centered_point_total y) L
  rw [iterate_lazyAverage_sub_const] at hb
  exact (mul_le_mul_of_nonneg_left
    (coordinate_sq_le_squaredMass _ x) (by positivity)).trans
    (hb.trans (centered_point_squaredMass y))

end BabaiFiniteAverage

-- Source module: BabaiFiniteWordAverage
/-!
# The common finite law of labelled lazy words

The sample space consists of all labelled words, not distinct group values.
The reversed product makes the first sampled letter act first.
-/

namespace BabaiFiniteAverage

open BabaiNormalizerEscape

variable {G I X : Type*} [Group G]

@[simp] theorem wordEval_zero (s : I → G) (w : Fin 0 → Bool × I) :
    wordEval s w = 1 := by
  simp [wordEval]

@[simp] theorem wordEval_cons (s : I → G) {L : ℕ}
    (a : Bool × I) (w : Fin L → Bool × I) :
    wordEval s (Fin.cons a w) = wordEval s w * lazyLetter s a := by
  simp [wordEval, List.ofFn_succ, List.reverse_cons, List.prod_append]

private def wordConsEquiv (A : Type*) (L : ℕ) :
    (A × (Fin L → A)) ≃ (Fin (L + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun j => w j.succ)
  left_inv p := by simp
  right_inv w := by ext j; exact Fin.cases rfl (fun _ => rfl) j

private theorem sum_word_cons [Fintype I] (L : ℕ)
    (H : (Fin (L + 1) → Bool × I) → ℝ) :
    (∑ w, H w) = ∑ a, ∑ w, H (Fin.cons a w) := by
  classical
  rw [← Fintype.sum_prod_type' (fun a w => H (Fin.cons a w))]
  exact (Fintype.sum_equiv (wordConsEquiv (Bool × I) L)
    (fun p => H (Fin.cons p.1 p.2)) H (fun _ => rfl)).symm

@[simp] theorem wordExpectation_zero [Fintype I] (s : I → G) (F : G → ℝ) :
    wordExpectation s 0 F = F 1 := by
  classical
  simp [wordExpectation]

/-- Peel off the first sampled label, retaining all label multiplicities. -/
theorem wordExpectation_succ [Fintype I] (s : I → G) (L : ℕ) (F : G → ℝ) :
    wordExpectation s (L + 1) F =
      (∑ a : Bool × I,
        wordExpectation s L (fun g => F (g * lazyLetter s a))) /
        (Fintype.card (Bool × I) : ℝ) := by
  classical
  unfold wordExpectation
  rw [sum_word_cons]
  simp_rw [wordEval_cons]
  rw [← Finset.sum_div]
  rw [div_div]
  congr 1
  simp [pow_succ, Nat.cast_mul, mul_comm]

/-- One group-valued law simultaneously realizes every action's lazy walk. -/
theorem wordExpectation_action [Fintype I] [Nonempty I]
    (s : I → G) (ρ : G →* Equiv.Perm X) (f : X → ℝ) (x : X) (L : ℕ) :
    wordExpectation s L (fun g => f (ρ g x)) =
      ((lazyAverage (fun i => ρ (s i)))^[L]) f x := by
  classical
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
      rw [wordExpectation_succ]
      simp_rw [map_mul, Equiv.Perm.mul_apply, ih]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, lazyLetter, Bool.false_eq_true, ↓reduceIte,
        map_one, Equiv.Perm.one_apply, Finset.sum_const, nsmul_eq_mul,
        Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      rw [Function.iterate_succ_apply']
      let h := ((lazyAverage (fun i => ρ (s i)))^[L]) f
      change ((∑ i, h (ρ (s i) x)) + (Fintype.card I : ℝ) * h x) /
          (2 * Fintype.card I) =
        (h x + (∑ i, h (ρ (s i) x)) / Fintype.card I) / 2
      have hI : (Fintype.card I : ℝ) ≠ 0 := by positivity
      field_simp
      ring

theorem wordExpectation_congr [Fintype I] (s : I → G) (L : ℕ)
    {F H : G → ℝ} (h : ∀ w : Fin L → Bool × I,
      F (wordEval s w) = H (wordEval s w)) :
    wordExpectation s L F = wordExpectation s L H := by
  classical
  unfold wordExpectation
  congr 1
  exact Finset.sum_congr rfl (fun w _ => h w)

theorem wordExpectation_const [Fintype I] [Nonempty I]
    (s : I → G) (L : ℕ) (c : ℝ) :
    wordExpectation s L (fun _ => c) = c := by
  classical
  unfold wordExpectation
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (Fintype.card (Fin L → Bool × I) : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ c h

@[simp] theorem wordExpectation_one [Fintype I] [Nonempty I]
    (s : I → G) (L : ℕ) :
    wordExpectation s L (fun _ => 1) = 1 :=
  wordExpectation_const s L 1

theorem wordExpectation_add [Fintype I] (s : I → G) (L : ℕ)
    (F H : G → ℝ) :
    wordExpectation s L (fun g => F g + H g) =
      wordExpectation s L F + wordExpectation s L H := by
  classical
  simp [wordExpectation, Finset.sum_add_distrib, add_div]

theorem wordExpectation_smul [Fintype I] (s : I → G) (L : ℕ)
    (c : ℝ) (F : G → ℝ) :
    wordExpectation s L (fun g => c * F g) = c * wordExpectation s L F := by
  classical
  simp [wordExpectation, ← Finset.mul_sum, mul_div_assoc]

theorem wordExpectation_sub [Fintype I] (s : I → G) (L : ℕ)
    (F H : G → ℝ) :
    wordExpectation s L (fun g => F g - H g) =
      wordExpectation s L F - wordExpectation s L H := by
  classical
  simp [wordExpectation, Finset.sum_sub_distrib, sub_div]

theorem wordExpectation_mono [Fintype I] (s : I → G) (L : ℕ)
    {F H : G → ℝ} (h : ∀ g, F g ≤ H g) :
    wordExpectation s L F ≤ wordExpectation s L H := by
  classical
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun w _ => h (wordEval s w)) (Nat.cast_nonneg _)

theorem lazyLetter_shortWord (s : I → G) {S : Set G}
    (hs : ∀ i, s i ∈ S ∨ (s i)⁻¹ ∈ S) (a : Bool × I) :
    ShortWord S (lazyLetter s a) 1 := by
  rcases a with ⟨b, i⟩
  cases b
  · exact (ShortWord.one S).mono (by omega)
  · rcases hs i with h | h
    · exact ShortWord.letter h
    · simpa [lazyLetter] using (ShortWord.letter h).inv

/-- Every outcome is an actual expanded symmetric word of length at most `L`. -/
theorem wordEval_shortWord (s : I → G) {S : Set G}
    (hs : ∀ i, s i ∈ S ∨ (s i)⁻¹ ∈ S) {L : ℕ}
    (w : Fin L → Bool × I) : ShortWord S (wordEval s w) L := by
  have h := ShortWord.list_substitution
    (List.ofFn fun j => lazyLetter s (w j)).reverse 1 (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ha)
      exact lazyLetter_shortWord s hs (w j))
  simpa [wordEval] using h

end BabaiFiniteAverage

-- Source module: BabaiImagePrescriptions
/-!
# Accuracy of short-word image prescriptions

A prescription has distinct domain points and distinct target points. Its
uniform permutation probability is the reciprocal of a descending factorial.
The same labelled word law is used for every prescription.
-/

namespace BabaiImagePrescriptions

variable {X G I : Type*}

def Prescribes (π : Equiv.Perm X) (pairs : List (X × X)) : Prop :=
  ∀ p ∈ pairs, π p.1 = p.2

noncomputable def probability [Group G] [Fintype I]
    (ρ : G →* Equiv.Perm X) (s : I → G) (L : ℕ)
    (pairs : List (X × X)) : ℝ := by
  classical
  exact BabaiFiniteAverage.wordExpectation s L
    (fun g => if Prescribes (ρ g) pairs then 1 else 0)

def Accurate {n : ℕ} [Group G] [Fintype I]
    (ρ : G →* Equiv.Perm (Fin n)) (s : I → G) (L : ℕ)
    (ε : ℝ) : Prop :=
  ∀ pairs : List (Fin n × Fin n), pairs.length ≤ 4 →
    (pairs.map Prod.fst).Nodup → (pairs.map Prod.snd).Nodup →
    |probability ρ s L pairs - (n.descFactorial pairs.length : ℝ)⁻¹| ≤ ε

end BabaiImagePrescriptions

-- Source module: BabaiAlternatingWordMixing
/-!
# A common short-word law for alternating image prescriptions

The state space for an r-point prescription is the space of injective ordered
r-tuples. Paths have the exact state-space cardinality bound, while the
labelled signed lazy word law is independent of r.
-/

namespace BabaiAlternatingWordMixing

open BabaiFiniteAverage BabaiImagePrescriptions BabaiShortActionWords

variable {n r : ℕ} {I : Type*}

theorem alternating_tuple_transport (hn : 6 ≤ n) (hr : r ≤ 4)
    (x y : Fin r ↪ Fin n) :
    ∃ g : alternatingGroup (Fin n), g • x = y := by
  let _ := alternatingGroup.isMultiplyPretransitive (Fin n)
  let _ : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) r :=
    MulAction.isMultiplyPretransitive_of_le
      (n := Nat.card (Fin n) - 2)
      (by simp only [Nat.card_fin]; omega) (by simp)
  exact MulAction.exists_smul_eq _ x y

theorem tuple_card_eq (n r : ℕ) :
    Fintype.card (Fin r ↪ Fin n) = n.descFactorial r := by
  simp [Fintype.card_embedding_eq]

theorem tuple_card_le (n : ℕ) (hn : 1 ≤ n) (hr : r ≤ 4) :
    Fintype.card (Fin r ↪ Fin n) ≤ n ^ 4 := by
  calc
    Fintype.card (Fin r ↪ Fin n) ≤ Fintype.card (Fin r → Fin n) :=
      Fintype.card_le_of_injective (fun f => (f : Fin r → Fin n))
        (fun _ _ h => Function.Embedding.coe_injective h)
    _ = n ^ r := by simp
    _ ≤ n ^ 4 := Nat.pow_le_pow_right hn hr

private theorem point_error_bound {D d : ℝ} (hn : 1000 ≤ n)
    (hDpos : 0 < D) (hD : D ≤ 16 * (n : ℝ) ^ 14)
    (h : (1 + (n : ℝ) ^ 50 / D) * d ^ 2 ≤ 1) :
    |d| ≤ 1 / (n : ℝ) ^ 10 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hp : (16 : ℝ) ≤ (n : ℝ) ^ 16 :=
    hn16.trans (le_self_pow₀ hn1 (by decide : 16 ≠ 0))
  have hdiv : (n : ℝ) ^ 50 / D * d ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg d]
  have hmul : (n : ℝ) ^ 50 * d ^ 2 ≤ D := by
    have hf : (n : ℝ) ^ 50 * d ^ 2 / D ≤ 1 := by
      simpa only [div_mul_eq_mul_div] using hdiv
    simpa only [one_mul] using (div_le_iff₀ hDpos).mp hf
  have hs : d ^ 2 ≤ 16 / (n : ℝ) ^ 36 := by
    apply (le_div_iff₀ (pow_pos hnpos 36)).mpr
    have hpow : (n : ℝ) ^ 50 = (n : ℝ) ^ 36 * (n : ℝ) ^ 14 := by ring
    rw [hpow] at hmul
    nlinarith [pow_pos hnpos 14]
  have hsmall : 16 / (n : ℝ) ^ 36 ≤ (1 / (n : ℝ) ^ 10) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hnpos 36)).mpr
    have heq : (1 / (n : ℝ) ^ 10) ^ 2 * (n : ℝ) ^ 36 = (n : ℝ) ^ 16 := by
      field_simp
    rwa [heq]
  exact (sq_le_sq₀ (abs_nonneg d) (by positivity)).mp
    (by simpa only [sq_abs] using hs.trans hsmall)

def domainEmbedding (pairs : List (Fin n × Fin n))
    (h : (pairs.map Prod.fst).Nodup) : Fin pairs.length ↪ Fin n where
  toFun i := (pairs.get i).1
  inj' := by
    intro i j hij
    have he := h.injective_get
    apply Fin.ext
    have hh := he (a₁ := ⟨i.val, by simp only [List.length_map]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by simp only [List.length_map]; exact j.isLt⟩) (by simpa using hij)
    exact congrArg (fun k : Fin (pairs.map Prod.fst).length => k.val) hh

def targetEmbedding (pairs : List (Fin n × Fin n))
    (h : (pairs.map Prod.snd).Nodup) : Fin pairs.length ↪ Fin n where
  toFun i := (pairs.get i).2
  inj' := by
    intro i j hij
    have he := h.injective_get
    apply Fin.ext
    have hh := he (a₁ := ⟨i.val, by simp only [List.length_map]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by simp only [List.length_map]; exact j.isLt⟩) (by simpa using hij)
    exact congrArg (fun k : Fin (pairs.map Prod.snd).length => k.val) hh

theorem prescribes_iff_embedding_eq
    (pairs : List (Fin n × Fin n))
    (hdom : (pairs.map Prod.fst).Nodup)
    (htar : (pairs.map Prod.snd).Nodup)
    (g : alternatingGroup (Fin n)) :
    Prescribes g.val pairs ↔
      g • domainEmbedding pairs hdom = targetEmbedding pairs htar := by
  constructor
  · intro h
    apply Function.Embedding.ext
    intro i
    exact h (pairs.get i) (List.get_mem _ _)
  · intro h p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact congrArg (fun e : Fin pairs.length ↪ Fin n => e i) h

theorem accurate_signedWords [Fintype I] [Nonempty I]
    (hn : 1000 ≤ n) (hI : Fintype.card I ≤ n ^ 2)
    (s : I → alternatingGroup (Fin n))
    (hgen : Subgroup.closure (Set.range s) = ⊤) :
    Accurate (alternatingGroup (Fin n)).subtype (signedLetters s)
      (n ^ 50) (1 / (n : ℝ) ^ 10) := by
  classical
  intro pairs hr hdom htar
  let x := domainEmbedding pairs hdom
  let y := targetEmbedding pairs htar
  let _ : Nonempty (Fin pairs.length ↪ Fin n) := ⟨x⟩
  let ρ := MulAction.toPermHom (alternatingGroup (Fin n))
    (Fin pairs.length ↪ Fin n)
  have hpath := signedLetters_shortPaths ρ s hgen
    (fun a b => alternating_tuple_transport (by omega) hr a b)
  have hb := iterate_point_mass_bound (fun a => ρ (signedLetters s a))
    hpath (n ^ 50) x y
  have hprob :
      probability (alternatingGroup (Fin n)).subtype (signedLetters s)
        (n ^ 50) pairs =
      ((lazyAverage (fun a => ρ (signedLetters s a)))^[n ^ 50])
        (fun z => if z = y then 1 else 0) x := by
    rw [probability, ← wordExpectation_action (signedLetters s) ρ _ x]
    apply wordExpectation_congr
    intro w
    congr 1
    exact propext (prescribes_iff_embedding_eq pairs hdom htar _)
  rw [← hprob, tuple_card_eq] at hb
  have hM : (Fintype.card (I ⊕ I) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    simp only [Fintype.card_sum, Nat.cast_add]
    have hi : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hI
    linarith
  have hN : (n.descFactorial pairs.length : ℝ) ≤ (n : ℝ) ^ 4 := by
    exact_mod_cast (by simpa only [tuple_card_eq] using tuple_card_le n (by omega) hr)
  have hNpos : (0 : ℝ) < (n.descFactorial pairs.length : ℝ) := by
    rw [← tuple_card_eq]
    positivity
  apply point_error_bound hn
    (D := 8 * (Fintype.card (I ⊕ I) : ℝ) *
      (n.descFactorial pairs.length : ℝ) ^ 3)
  · positivity
  · calc
      8 * (Fintype.card (I ⊕ I) : ℝ) *
          (n.descFactorial pairs.length : ℝ) ^ 3
          ≤ 8 * (2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 4) ^ 3 := by
            gcongr
      _ = 16 * (n : ℝ) ^ 14 := by ring
  · simpa only [Nat.cast_pow] using hb

theorem exists_accurate_original_alphabet (hn : 1000 ≤ n)
    (S : Set (alternatingGroup (Fin n)))
    (hS : Subgroup.closure S = ⊤) :
    ∃ T : Finset (alternatingGroup (Fin n)),
      (↑T : Set (alternatingGroup (Fin n))) ⊆ S ∧ T.Nonempty ∧
      T.card ≤ n ^ 2 ∧
      Accurate (alternatingGroup (Fin n)).subtype
        (signedLetters (fun i : T => i.val)) (n ^ 50) (1 / (n : ℝ) ^ 10) ∧
      ∀ w : Fin (n ^ 50) → Bool × (T ⊕ T),
        BabaiNormalizerEscape.ShortWord S
          (wordEval (signedLetters (fun i : T => i.val)) w) (n ^ 50) := by
  classical
  obtain ⟨T, hsub, hgen, hne, hcard⟩ :=
    alternating_generators_card_le_sq (by omega) S hS
  let _ : Nonempty T := hne.to_subtype
  refine ⟨T, hsub, hne, hcard, ?_, ?_⟩
  · apply accurate_signedWords hn (by simpa using hcard)
    have hrange : Set.range (fun i : T => i.val) = (↑T : Set _) := by
      ext a
      simp
    rw [hrange]
    exact hgen
  · intro w
    apply wordEval_shortWord
    intro i
    cases i with
    | inl a => exact Or.inl (hsub a.property)
    | inr a => exact Or.inr (by simpa [signedLetters] using hsub a.property)

end BabaiAlternatingWordMixing

-- Source module: BabaiBalancedLocalization
/-!
# Balanced commutator localization with expanded word cost

This formalizes the balanced-tree step of Section 9.3 of
`babai-rough-cycle-unordered-next.md`. Normal subgroups represent block kernels.
The short noncommuting-conjugate property on the target quotient is an explicit
hypothesis; no prime-degree recognition or diameter theorem is assumed proved.
-/

namespace BabaiBalancedLocalization

open BabaiNormalizerEscape
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Every occurrence of each child and conjugator is expanded. -/
theorem shortWord_conjugate_commutator
    {S : Set G} {u v h : G} {U V T : ℕ}
    (hu : ShortWord S u U) (hv : ShortWord S v V)
    (hh : ShortWord S h T) :
    ShortWord S ⁅u, h * v * h⁻¹⁆ (2 * U + 2 * V + 4 * T) := by
  have hc := (hh.mul hv).mul hh.inv
  rw [commutatorElement_def]
  convert ((hu.mul hc).mul hu.inv).mul hc.inv using 1
  omega

end BabaiBalancedLocalization

-- Source module: BabaiRefinedCommutator
/-!
# Refined support bounds for permutation commutators

For finite permutations, the support of a commutator lies in the support
intersection and its two images. Counting the overlaps with the original
intersection gives a subtraction-free refinement of the usual factor-three
bound. An anchored conjugation supplies a deterministic nonidentity witness.
-/

namespace BabaiRefinedCommutator

open scoped commutatorElement

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The actual commutator is supported in the support intersection and its
images under the two permutations. -/
theorem commutator_support_subset (σ τ : Equiv.Perm Ω) :
    ⁅σ, τ⁆.support ⊆
      (σ.support ∩ τ.support) ∪
        (σ.support ∩ τ.support).image σ ∪
        (σ.support ∩ τ.support).image τ := by
  intro x hx
  by_contra hout
  have hI : x ∉ σ.support ∩ τ.support := fun h =>
    hout (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hσI : x ∉ (σ.support ∩ τ.support).image σ := fun h =>
    hout (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hτI : x ∉ (σ.support ∩ τ.support).image τ := fun h =>
    hout (Finset.mem_union_right _ h)
  apply Equiv.Perm.mem_support.mp hx
  by_cases hσ : x ∈ σ.support
  · have hτ : x ∉ τ.support := fun h => hI (Finset.mem_inter.mpr ⟨hσ, h⟩)
    have hτfix : τ x = x := by simpa only [Equiv.Perm.mem_support, not_not] using hτ
    have hτinvfix : τ⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hτfix.symm
    have hpreσ : σ⁻¹ x ∈ σ.support := by
      apply Equiv.Perm.apply_mem_support.mp
      simpa using hσ
    have hpreτ : σ⁻¹ x ∉ τ.support := by
      intro h
      apply hσI
      exact Finset.mem_image.mpr
        ⟨σ⁻¹ x, Finset.mem_inter.mpr ⟨hpreσ, h⟩, by simp⟩
    have hpreτfix : τ (σ⁻¹ x) = σ⁻¹ x := by
      simpa only [Equiv.Perm.mem_support, not_not] using hpreτ
    change σ (τ (σ⁻¹ (τ⁻¹ x))) = x
    rw [hτinvfix, hpreτfix]
    simp
  · have hσfix : σ x = x := by simpa only [Equiv.Perm.mem_support, not_not] using hσ
    by_cases hτ : x ∈ τ.support
    · have hpreτ : τ⁻¹ x ∈ τ.support := by
        apply Equiv.Perm.apply_mem_support.mp
        simpa using hτ
      have hpreσ : τ⁻¹ x ∉ σ.support := by
        intro h
        apply hτI
        exact Finset.mem_image.mpr
          ⟨τ⁻¹ x, Finset.mem_inter.mpr ⟨h, hpreτ⟩, by simp⟩
      have hpreσfix : σ (τ⁻¹ x) = τ⁻¹ x := by
        simpa only [Equiv.Perm.mem_support, not_not] using hpreσ
      have hpreσinvfix : σ⁻¹ (τ⁻¹ x) = τ⁻¹ x :=
        Equiv.Perm.inv_eq_iff_eq.mpr hpreσfix.symm
      change σ (τ (σ⁻¹ (τ⁻¹ x))) = x
      rw [hpreσinvfix]
      simpa using hσfix
    · have hτfix : τ x = x := by
        simpa only [Equiv.Perm.mem_support, not_not] using hτ
      have hσinvfix : σ⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hσfix.symm
      have hτinvfix : τ⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hτfix.symm
      simp [commutatorElement_def, Equiv.Perm.mul_apply, hτinvfix, hσinvfix,
        hτfix, hσfix]

/-- A Nat-valued refined bound, retaining both overlaps and requiring no
subtraction or nonemptiness hypothesis. -/
theorem commutator_support_card_refined (σ τ : Equiv.Perm Ω) :
    let I := σ.support ∩ τ.support
    ⁅σ, τ⁆.support.card + (I ∩ I.image σ).card + (I ∩ I.image τ).card ≤
      3 * I.card := by
  dsimp only
  let I := σ.support ∩ τ.support
  have hsupport := Finset.card_le_card (commutator_support_subset σ τ)
  have hfirst := Finset.card_union_add_card_inter I (I.image σ)
  have hsecond := Finset.card_union_add_card_inter (I ∪ I.image σ) (I.image τ)
  have hoverlap : (I ∩ I.image τ).card ≤ ((I ∪ I.image σ) ∩ I.image τ).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_union_left))
  have hσcard := Finset.card_image_of_injective I σ.injective
  have hτcard := Finset.card_image_of_injective I τ.injective
  change ⁅σ, τ⁆.support.card + (I ∩ I.image σ).card + (I ∩ I.image τ).card ≤
    3 * I.card
  change ⁅σ, τ⁆.support.card ≤ ((I ∪ I.image σ) ∪ I.image τ).card at hsupport
  omega

/-- Fixing a moved point while sending its image outside the original support
forces a nonidentity commutator with the conjugate. -/
theorem conjugate_commutator_ne_one_of_anchor
    (σ g : Equiv.Perm Ω) (a : Ω)
    (ha : a ∈ σ.support) (hga : g a = a)
    (hout : g (σ a) ∉ σ.support) :
    ⁅σ, g * σ * g⁻¹⁆ ≠ 1 := by
  let τ := g * σ * g⁻¹
  have hginv : g⁻¹ a = a := Equiv.Perm.inv_eq_iff_eq.mpr hga.symm
  have hτa : τ a = g (σ a) := by
    simp only [τ, Equiv.Perm.mul_apply, hginv]
  have hσc : σ (g (σ a)) = g (σ a) := by
    simpa only [Equiv.Perm.mem_support, not_not] using hout
  intro hcomm
  have hmul := commutatorElement_eq_one_iff_mul_comm.mp hcomm
  have heval := congrArg (fun p : Equiv.Perm Ω => p a) hmul
  have heq : τ (σ a) = τ a := by
    change σ (τ a) = τ (σ a) at heval
    rw [hτa, hσc] at heval
    exact heval.symm.trans hτa.symm
  exact Equiv.Perm.mem_support.mp ha (τ.injective heq)

end BabaiRefinedCommutator

-- Source module: BabaiSupportMoments
/-!
# Support contraction from collision-free image prescriptions

All expectations below use the labelled finite word space. The three
statistics are intersections of supports of actual permutations.
-/

namespace BabaiSupportMoments

open BabaiFiniteAverage BabaiImagePrescriptions
open scoped commutatorElement

variable {Ω G I T : Type*} [Fintype Ω] [DecidableEq Ω]

private noncomputable def hitCount [DecidableEq T] (D : Finset T)
    (P : T → List (Ω × Ω)) (g : Equiv.Perm Ω) : ℕ := by
  classical
  exact (D.filter fun t => Prescribes g (P t)).card

omit [Fintype Ω] [DecidableEq Ω] in
private theorem expectation_hits [Group G] [Fintype I] [DecidableEq T]
    (ρ : G →* Equiv.Perm Ω) (s : I → G) (L : ℕ)
    (D : Finset T) (P : T → List (Ω × Ω)) :
    wordExpectation s L (fun g => (hitCount D P (ρ g) : ℝ)) =
      ∑ t ∈ D, probability ρ s L (P t) := by
  classical
  simp only [hitCount, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, wordExpectation, probability]
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

private theorem expectation_mono_on_words [Group G] [Fintype I]
    (s : I → G) (L : ℕ) {F H : G → ℝ}
    (h : ∀ w : Fin L → Bool × I, F (wordEval s w) ≤ H (wordEval s w)) :
    wordExpectation s L F ≤ wordExpectation s L H := by
  classical
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun w _ => h w) (Nat.cast_nonneg _)

private theorem hits_bounds {n : ℕ} [Group G] [Fintype I] [DecidableEq T]
    (ρ : G →* Equiv.Perm (Fin n)) (s : I → G) (L : ℕ) (ε : ℝ)
    (hacc : Accurate ρ s L ε) (D : Finset T)
    (P : T → List (Fin n × Fin n)) (r : ℕ)
    (hlen : ∀ t ∈ D, (P t).length = r)
    (hdom : ∀ t ∈ D, ((P t).map Prod.fst).Nodup)
    (hran : ∀ t ∈ D, ((P t).map Prod.snd).Nodup) (hr : r ≤ 4 := by norm_num) :
    (D.card : ℝ) * ((n.descFactorial r : ℝ)⁻¹ - ε) ≤
      wordExpectation s L (fun g => (hitCount D P (ρ g) : ℝ)) ∧
    wordExpectation s L (fun g => (hitCount D P (ρ g) : ℝ)) ≤
      (D.card : ℝ) * ((n.descFactorial r : ℝ)⁻¹ + ε) := by
  classical
  rw [expectation_hits]
  constructor
  · calc
      _ = ∑ _t ∈ D, ((n.descFactorial r : ℝ)⁻¹ - ε) := by simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun t ht => by
        have h := (abs_le.mp (hacc (P t) (by rw [hlen t ht]; exact hr)
          (hdom t ht) (hran t ht))).1
        rw [hlen t ht] at h
        linarith
  · calc
      _ ≤ ∑ _t ∈ D, ((n.descFactorial r : ℝ)⁻¹ + ε) :=
        Finset.sum_le_sum fun t ht => by
          have h := (abs_le.mp (hacc (P t) (by rw [hlen t ht]; exact hr)
            (hdom t ht) (hran t ht))).2
          rw [hlen t ht] at h
          linarith
      _ = _ := by simp [mul_add]

private noncomputable def edges (σ : Equiv.Perm Ω) (Z : Finset Ω) : Finset Ω :=
  σ.support \ (Z ∪ Z.image (σ⁻¹ : Equiv.Perm Ω))

private theorem mem_edges (σ : Equiv.Perm Ω) (Z : Finset Ω) (x : Ω) :
    x ∈ edges σ Z ↔ x ∈ σ.support ∧ x ∉ Z ∧ σ x ∉ Z := by
  classical
  have hi : x ∈ Z.image (σ⁻¹ : Equiv.Perm Ω) ↔ σ x ∈ Z := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have he' : σ x = y := by rw [← he]; simp
      exact he' ▸ hy
    · intro hx
      exact Finset.mem_image.mpr ⟨σ x, hx, by simp⟩
  simp only [edges, Finset.mem_sdiff, Finset.mem_union, hi, not_or]

private theorem edges_card (σ : Equiv.Perm Ω) (Z : Finset Ω) :
    σ.support.card ≤ (edges σ Z).card + 2 * Z.card := by
  have h := Finset.card_le_card_sdiff_add_card (s := σ.support)
    (t := Z ∪ Z.image (σ⁻¹ : Equiv.Perm Ω))
  have hu := Finset.card_union_le Z (Z.image (σ⁻¹ : Equiv.Perm Ω))
  have hi := Finset.card_image_le (s := Z) (f := (σ⁻¹ : Equiv.Perm Ω))
  change σ.support.card ≤ (edges σ Z).card + _ at h
  omega

private noncomputable def intersection (σ g : Equiv.Perm Ω) : Finset Ω :=
  σ.support ∩ σ.support.image g

private noncomputable def overlapJ (σ g : Equiv.Perm Ω) : Finset Ω :=
  intersection σ g ∩ (intersection σ g).image σ

private noncomputable def overlapH (σ g : Equiv.Perm Ω) : Finset Ω :=
  intersection σ g ∩ (intersection σ g).image (g * σ * g⁻¹)

private noncomputable def score (σ g : Equiv.Perm Ω) : ℝ :=
  3 * (intersection σ g).card - (overlapJ σ g).card - (overlapH σ g).card

private theorem support_conjugate (σ g : Equiv.Perm Ω) :
    (g * σ * g⁻¹).support = σ.support.image g := by
  classical
  ext x
  simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨g⁻¹ x, ?_, by simp⟩
    intro h
    apply hx
    rw [h]
    simp
  · rintro ⟨y, hy, rfl⟩ h
    apply hy
    apply g.injective
    simpa using h

private theorem support_le_score (σ g : Equiv.Perm Ω) :
    (⁅σ, g * σ * g⁻¹⁆.support.card : ℝ) ≤ score σ g := by
  have h := BabaiRefinedCommutator.commutator_support_card_refined σ (g * σ * g⁻¹)
  dsimp only at h
  rw [support_conjugate] at h
  have hc : ((⁅σ, g * σ * g⁻¹⁆.support.card +
      (overlapJ σ g).card + (overlapH σ g).card : ℕ) : ℝ) ≤
      ((3 * (intersection σ g).card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hc
  unfold score
  linarith

private def anchors (a b c : Ω) : List (Ω × Ω) := [(a,a), (b,c)]

omit [Fintype Ω] [DecidableEq Ω] in
private theorem prescribes_anchors (g : Equiv.Perm Ω) (a b c : Ω) :
    Prescribes g (anchors a b c) ↔ g a = a ∧ g b = c := by
  simp [Prescribes, anchors]

private noncomputable def gate (a b c : Ω) (g : Equiv.Perm Ω) (v : ℝ) : ℝ :=
  if g a = a ∧ g b = c then v else 0

private noncomputable def mFamily (σ : Equiv.Perm Ω) (a : Ω) :
    Finset (Ω × Ω) :=
  (σ.support \ {a, σ a}) ×ˢ (σ.support \ {a})

private def mPairs (a b c : Ω) (t : Ω × Ω) : List (Ω × Ω) :=
  anchors a b c ++ [t]

private noncomputable def jFamily (σ : Equiv.Perm Ω) (a : Ω) :
    Finset (Ω × (Ω × Ω)) :=
  edges σ {a} ×ˢ (σ.support \ {a, σ a}).offDiag

private def jPairs (σ : Equiv.Perm Ω) (a c : Ω) (t : Ω × (Ω × Ω)) :
    List (Ω × Ω) :=
  anchors a (σ a) c ++ [(t.2.1, t.1), (t.2.2, σ t.1)]

private noncomputable def hFamily (σ : Equiv.Perm Ω) (a : Ω) :
    Finset (Ω × (Ω × Ω)) :=
  edges σ {a, σ a} ×ˢ (σ.support \ {a}).offDiag

private def hPairs (σ : Equiv.Perm Ω) (a c : Ω) (t : Ω × (Ω × Ω)) :
    List (Ω × Ω) :=
  anchors a (σ a) c ++ [(t.1, t.2.1), (σ t.1, t.2.2)]

private theorem m_count (σ g : Equiv.Perm Ω) (a c : Ω)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support)
    (hg : g a = a ∧ g (σ a) = c) :
    (intersection σ g).card = 1 + hitCount (mFamily σ a) (mPairs a (σ a) c) g := by
  classical
  have hia : a ∈ intersection σ g :=
    Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨a, ha, hg.1⟩⟩
  have heq : hitCount (mFamily σ a) (mPairs a (σ a) c) g =
      ((intersection σ g).erase a).card := by
    unfold hitCount
    apply Finset.card_bij (fun t _ => t.2)
    · intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu, hx⟩ := Finset.mem_product.mp ht
      have hgu : g t.1 = t.2 := hp t (by simp [mPairs])
      have hx' := Finset.mem_sdiff.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr
        ⟨hx'.1, Finset.mem_image.mpr ⟨t.1, (Finset.mem_sdiff.mp hu).1, hgu⟩⟩⟩
      simpa using hx'.2
    · intro t ht u hu he
      have hpt := (Finset.mem_filter.mp ht).2
      have hpu := (Finset.mem_filter.mp hu).2
      have hgt : g t.1 = t.2 := hpt t (by simp [mPairs])
      have hgu : g u.1 = u.2 := hpu u (by simp [mPairs])
      exact Prod.ext (g.injective (hgt.trans (he.trans hgu.symm))) he
    · intro x hx
      obtain ⟨hxa, hxi⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxA, hxg⟩ := Finset.mem_inter.mp hxi
      obtain ⟨y, hyA, hy⟩ := Finset.mem_image.mp hxg
      have hya : y ≠ a := by intro h; subst y; exact hxa (hy.symm.trans hg.1)
      have hyb : y ≠ σ a := by
        intro h
        subst y
        have hxc : x = c := hy.symm.trans hg.2
        exact hc (hxc ▸ hxA)
      refine ⟨(y,x), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_product.mpr ⟨by simp [hyA, hya, hyb],
          by simp [hxA, hxa]⟩
      · simpa [Prescribes, mPairs, anchors] using ⟨hg.1, hg.2, hy⟩
  have he := Finset.card_erase_add_one hia
  omega

private theorem j_count_le (σ g : Equiv.Perm Ω) (a c : Ω) :
    hitCount (jFamily σ a) (jPairs σ a c) g ≤ (overlapJ σ g).card := by
  classical
  unfold hitCount
  apply Finset.card_le_card_of_injOn (fun t => σ t.1)
  · intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨he, hu⟩ := Finset.mem_product.mp ht
    obtain ⟨hxA, _, _⟩ := (mem_edges σ {a} t.1).mp he
    obtain ⟨huA, hvA, _⟩ := Finset.mem_offDiag.mp hu
    have hgu : g t.2.1 = t.1 := hp (t.2.1, t.1) (by simp [jPairs])
    have hgv : g t.2.2 = σ t.1 := hp (t.2.2, σ t.1) (by simp [jPairs])
    have hxi : t.1 ∈ intersection σ g :=
      Finset.mem_inter.mpr ⟨hxA, Finset.mem_image.mpr
        ⟨t.2.1, (Finset.mem_sdiff.mp huA).1, hgu⟩⟩
    have hσxi : σ t.1 ∈ intersection σ g :=
      Finset.mem_inter.mpr ⟨Equiv.Perm.apply_mem_support.mpr hxA,
        Finset.mem_image.mpr ⟨t.2.2, (Finset.mem_sdiff.mp hvA).1, hgv⟩⟩
    exact Finset.mem_inter.mpr ⟨hσxi, Finset.mem_image.mpr ⟨t.1, hxi, rfl⟩⟩
  · intro t ht u hu he
    have hpt := (Finset.mem_filter.mp ht).2
    have hpu := (Finset.mem_filter.mp hu).2
    have hx : t.1 = u.1 := σ.injective he
    have h1 : t.2.1 = u.2.1 := g.injective
      ((hpt (t.2.1, t.1) (by simp [jPairs])).trans
        (hx.trans (hpu (u.2.1, u.1) (by simp [jPairs])).symm))
    have h2 : t.2.2 = u.2.2 := g.injective
      ((hpt (t.2.2, σ t.1) (by simp [jPairs])).trans
        ((congrArg σ hx).trans (hpu (u.2.2, σ u.1) (by simp [jPairs])).symm))
    exact Prod.ext hx (Prod.ext h1 h2)

private theorem h_count_le (σ g : Equiv.Perm Ω) (a c : Ω) :
    hitCount (hFamily σ a) (hPairs σ a c) g ≤ (overlapH σ g).card := by
  classical
  unfold hitCount
  apply Finset.card_le_card_of_injOn (fun t => t.2.2)
  · intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨he, hv⟩ := Finset.mem_product.mp ht
    obtain ⟨huA, _, _⟩ := (mem_edges σ {a, σ a} t.1).mp he
    obtain ⟨hxA, hyA, _⟩ := Finset.mem_offDiag.mp hv
    have hgu : g t.1 = t.2.1 := hp (t.1, t.2.1) (by simp [hPairs])
    have hgv : g (σ t.1) = t.2.2 := hp (σ t.1, t.2.2) (by simp [hPairs])
    have hxi : t.2.1 ∈ intersection σ g :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1,
        Finset.mem_image.mpr ⟨t.1, huA, hgu⟩⟩
    have hyi : t.2.2 ∈ intersection σ g :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hyA).1,
        Finset.mem_image.mpr ⟨σ t.1, Equiv.Perm.apply_mem_support.mpr huA, hgv⟩⟩
    refine Finset.mem_inter.mpr ⟨hyi, Finset.mem_image.mpr ⟨t.2.1, hxi, ?_⟩⟩
    rw [← hgu]
    simpa using hgv
  · intro t ht u hu he
    have hpt := (Finset.mem_filter.mp ht).2
    have hpu := (Finset.mem_filter.mp hu).2
    have hx : t.1 = u.1 := σ.injective (g.injective
      ((hpt (σ t.1, t.2.2) (by simp [hPairs])).trans
        (he.trans (hpu (σ u.1, u.2.2) (by simp [hPairs])).symm)))
    have h1 : t.2.1 = u.2.1 :=
      (hpt (t.1, t.2.1) (by simp [hPairs])).symm.trans
        ((congrArg g hx).trans (hpu (u.1, u.2.1) (by simp [hPairs])))
    exact Prod.ext hx (Prod.ext h1 he)

private theorem family_cards (σ : Equiv.Perm Ω) (a : Ω)
    (ha : a ∈ σ.support) (hk : 4 ≤ σ.support.card) :
    (mFamily σ a).card = (σ.support.card - 2) * (σ.support.card - 1) ∧
    (σ.support.card - 2)^2 * (σ.support.card - 3) ≤ (jFamily σ a).card ∧
    (σ.support.card - 4) * (σ.support.card - 1) * (σ.support.card - 2) ≤
      (hFamily σ a).card := by
  classical
  have hba : σ a ≠ a := Equiv.Perm.mem_support.mp ha
  have hb : σ a ∈ σ.support := Equiv.Perm.apply_mem_support.mpr ha
  have hU : (σ.support \ {a, σ a}).card = σ.support.card - 2 := by
    have hsub : {a, σ a} ⊆ σ.support :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    rw [Finset.card_sdiff_of_subset hsub]
    simp [hba.symm]
  have hV : (σ.support \ {a}).card = σ.support.card - 1 := by
    rw [Finset.card_sdiff_of_subset (by simpa using ha)]
    simp
  have hJ := edges_card σ {a}
  have hH := edges_card σ {a, σ a}
  simp only [Finset.card_singleton] at hJ
  have htwo : ({a, σ a} : Finset Ω).card = 2 := by simp [hba.symm]
  rw [htwo] at hH
  have hJ' : σ.support.card - 2 ≤ (edges σ {a}).card := by omega
  have hH' : σ.support.card - 4 ≤ (edges σ {a, σ a}).card := by omega
  simp only [mFamily, jFamily, hFamily, Finset.card_product, Finset.offDiag_card,
    hU, hV]
  have hprod (x : ℕ) : x * x - x = x * (x - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  constructor
  · trivial
  constructor
  · have hs : σ.support.card - 2 - 1 = σ.support.card - 3 := by omega
    rw [hprod, hs]
    have h := Nat.mul_le_mul_right
      ((σ.support.card - 2) * (σ.support.card - 3)) hJ'
    nlinarith
  · have hs : σ.support.card - 1 - 1 = σ.support.card - 2 := by omega
    rw [hprod, hs]
    simpa only [mul_assoc] using Nat.mul_le_mul_right
      ((σ.support.card - 1) * (σ.support.card - 2)) hH'

private theorem m_valid (σ : Equiv.Perm Ω) (a c : Ω)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support) (t : Ω × Ω)
    (ht : t ∈ mFamily σ a) :
    ((mPairs a (σ a) c t).map Prod.fst).Nodup ∧
      ((mPairs a (σ a) c t).map Prod.snd).Nodup := by
  classical
  obtain ⟨hu, hx⟩ := Finset.mem_product.mp ht
  have hu' := Finset.mem_sdiff.mp hu
  have hx' := Finset.mem_sdiff.mp hx
  have hba := Equiv.Perm.mem_support.mp ha
  have hca : c ≠ a := by intro h; exact hc (h ▸ ha)
  have hcx : c ≠ t.2 := by intro h; exact hc (h ▸ hx'.1)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
  simp only [Finset.mem_singleton] at hx'
  simp only [mPairs, anchors, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.nodup_nil, not_or, and_true]
  tauto

private theorem j_valid (σ : Equiv.Perm Ω) (a c : Ω)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support) (t : Ω × (Ω × Ω))
    (ht : t ∈ jFamily σ a) :
    ((jPairs σ a c t).map Prod.fst).Nodup ∧
      ((jPairs σ a c t).map Prod.snd).Nodup := by
  classical
  obtain ⟨he, hu⟩ := Finset.mem_product.mp ht
  obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hu
  obtain ⟨hxA, hxa, hσxa⟩ := (mem_edges σ {a} t.1).mp he
  have hu' := Finset.mem_sdiff.mp hu
  have hv' := Finset.mem_sdiff.mp hv
  have hσxA : σ t.1 ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hxA
  have hba := Equiv.Perm.mem_support.mp ha
  have hσxx := Equiv.Perm.mem_support.mp hxA
  have hca : c ≠ a := by intro h; exact hc (h ▸ ha)
  have hcx : c ≠ t.1 := by intro h; exact hc (h ▸ hxA)
  have hcσx : c ≠ σ t.1 := by intro h; exact hc (h ▸ hσxA)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu' hv'
  simp only [Finset.mem_singleton] at hxa hσxa
  simp only [jPairs, anchors, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.nodup_nil, not_or, and_true]
  tauto

private theorem h_valid (σ : Equiv.Perm Ω) (a c : Ω)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support) (t : Ω × (Ω × Ω))
    (ht : t ∈ hFamily σ a) :
    ((hPairs σ a c t).map Prod.fst).Nodup ∧
      ((hPairs σ a c t).map Prod.snd).Nodup := by
  classical
  obtain ⟨he, hv⟩ := Finset.mem_product.mp ht
  obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hv
  obtain ⟨huA, hua, hσua⟩ := (mem_edges σ {a, σ a} t.1).mp he
  have hx' := Finset.mem_sdiff.mp hx
  have hy' := Finset.mem_sdiff.mp hy
  have hba := Equiv.Perm.mem_support.mp ha
  have hσuu := Equiv.Perm.mem_support.mp huA
  have hca : c ≠ a := by intro h; exact hc (h ▸ ha)
  have hcx : c ≠ t.2.1 := by intro h; exact hc (h ▸ hx'.1)
  have hcy : c ≠ t.2.2 := by intro h; exact hc (h ▸ hy'.1)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hua hσua
  simp only [Finset.mem_singleton] at hx' hy'
  simp only [hPairs, anchors, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.nodup_nil, not_or, and_true]
  tauto

omit [Fintype Ω] [DecidableEq Ω] in
private theorem hits_zero [DecidableEq T] (D : Finset T)
    (P : T → List (Ω × Ω)) (g : Equiv.Perm Ω) (a b c : Ω)
    (hP : ∀ t, Prescribes g (P t) → g a = a ∧ g b = c)
    (hg : ¬ (g a = a ∧ g b = c)) : hitCount D P g = 0 := by
  classical
  unfold hitCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro t _
  exact fun hp => hg (hP t hp)

private theorem m_gated (σ g : Equiv.Perm Ω) (a c : Ω)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support) :
    gate a (σ a) c g ((intersection σ g).card : ℝ) =
      gate a (σ a) c g 1 + hitCount (mFamily σ a) (mPairs a (σ a) c) g := by
  classical
  by_cases hg : g a = a ∧ g (σ a) = c
  · simp only [gate, if_pos hg]
    exact_mod_cast m_count σ g a c ha hc hg
  · have hz := hits_zero (mFamily σ a) (mPairs a (σ a) c) g a (σ a) c
      (fun t hp => ⟨hp (a,a) (by simp [mPairs, anchors]),
        hp (σ a,c) (by simp [mPairs, anchors])⟩) hg
    simp [gate, hg, hz]

private theorem j_gated (σ g : Equiv.Perm Ω) (a c : Ω) :
    (hitCount (jFamily σ a) (jPairs σ a c) g : ℝ) ≤
      gate a (σ a) c g ((overlapJ σ g).card : ℝ) := by
  classical
  by_cases hg : g a = a ∧ g (σ a) = c
  · simpa only [gate, if_pos hg] using
      (Nat.cast_le.mpr (j_count_le σ g a c) : (hitCount _ _ g : ℝ) ≤ _)
  · have hz := hits_zero (jFamily σ a) (jPairs σ a c) g a (σ a) c
      (fun t hp => ⟨hp (a,a) (by simp [jPairs, anchors]),
        hp (σ a,c) (by simp [jPairs, anchors])⟩) hg
    simp [gate, hg, hz]

private theorem h_gated (σ g : Equiv.Perm Ω) (a c : Ω) :
    (hitCount (hFamily σ a) (hPairs σ a c) g : ℝ) ≤
      gate a (σ a) c g ((overlapH σ g).card : ℝ) := by
  classical
  by_cases hg : g a = a ∧ g (σ a) = c
  · simpa only [gate, if_pos hg] using
      (Nat.cast_le.mpr (h_count_le σ g a c) : (hitCount _ _ g : ℝ) ≤ _)
  · have hz := hits_zero (hFamily σ a) (hPairs σ a c) g a (σ a) c
      (fun t hp => ⟨hp (a,a) (by simp [hPairs, anchors]),
        hp (σ a,c) (by simp [hPairs, anchors])⟩) hg
    simp [gate, hg, hz]

private theorem scalar_estimates (n k : ℝ) (hn : 1000 ≤ n)
    (hk : 100 < k) (hkn : 3 * k ≤ n) :
    1 + (k-2)*(k-1)/(n-2) ≤ k^2/n + 2 ∧
    k^3/n^2 - 7/9 ≤ (k-2)^2*(k-3)/((n-2)*(n-3)) ∧
    k^3/n^2 - 7/9 ≤ (k-4)*(k-1)*(k-2)/((n-2)*(n-3)) ∧
    3*k^2/n - 2*k^3/n^2 ≤ 7*k/9 ∧
    3*(1+(k-2)*(k-1))+(k-2)^2*(k-3)+(k-4)*(k-1)*(k-2) ≤ 5*n^3 := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hn2 : 0 < n-2 := by linarith
  have hn3 : 0 < n-3 := by linarith
  have hn2sq : 0 < n^2 := sq_pos_of_pos hn0
  have hd : 0 < (n-2)*(n-3) := mul_pos hn2 hn3
  have hksq : k^2 ≤ n^2/9 := by nlinarith [sq_nonneg (n-3*k)]
  have hden : (n-2)*(n-3) ≤ n^2 := by nlinarith
  have hAJ : k^3 - 7*k^2 ≤ (k-2)^2*(k-3) := by nlinarith
  have hAH : k^3 - 7*k^2 ≤ (k-4)*(k-1)*(k-2) := by nlinarith
  have hnum : 0 ≤ k^3 - 7*k^2 := by
    nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ k-7 by linarith)]
  have lower (x : ℝ) (hx : k^3 - 7*k^2 ≤ x) :
      k^3/n^2 - 7/9 ≤ x/((n-2)*(n-3)) := by
    calc
      k^3/n^2 - 7/9 ≤ (k^3-7*k^2)/n^2 := by
        apply (le_div_iff₀ hn2sq).2
        have he : (k^3/n^2)*n^2 = k^3 := div_mul_cancel₀ _ (ne_of_gt hn2sq)
        nlinarith
      _ ≤ (k^3-7*k^2)/((n-2)*(n-3)) :=
        div_le_div_of_nonneg_left hnum hd hden
      _ ≤ x/((n-2)*(n-3)) := div_le_div_of_nonneg_right hx hd.le
  refine ⟨?_, lower _ hAJ, lower _ hAH, ?_, ?_⟩
  · have h : (k-2)*(k-1)/(n-2) ≤ (k^2+n)/n := by
      apply (div_le_div_iff₀ hn2 hn0).2
      nlinarith [mul_nonneg (show 0 ≤ n-4 by linarith) hn0.le,
        mul_nonneg (show 0 ≤ 3*n-2*k by linarith) hk0]
    have he : (k^2+n)/n = k^2/n+1 := by rw [add_div, div_self hn0.ne']
    linarith
  · apply (le_div_iff₀ (show (0:ℝ) < 9 by norm_num)).2
    have he1 : (k^2/n)*n = k^2 := div_mul_cancel₀ _ hn0.ne'
    have he2 : (k^3/n^2)*n^2 = k^3 := div_mul_cancel₀ _ hn2sq.ne'
    have hf : 0 ≤ (n-3*k)*(7*n-6*k)*k :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk0
    have he : (3*k^2/n-2*k^3/n^2)*9*n^2 ≤ 7*k*n^2 := by
      field_simp
      nlinarith [hf]
    exact (mul_le_mul_iff_left₀ hn2sq).mp (by nlinarith [he])
  · have hk2 : k^2 ≤ n^2 := by nlinarith
    have hk3 : k^3 ≤ n^3 := by
      exact pow_le_pow_left₀ hk0 (by linarith) 3
    have hn23 : n^2 ≤ n^3 := by
      nlinarith [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by linarith)]
    nlinarith [sq_nonneg k]

private theorem scalar_contraction (n k : ℝ) (hn : 1000 ≤ n)
    (hk : 100 < k) (hkn : 3*k ≤ n) :
    0 ≤ (n*(n-1)*(n-2)*(n-3))⁻¹ - 1/n^10 ∧
    3*((n*(n-1))⁻¹ + (k-2)*(k-1)*(n*(n-1)*(n-2))⁻¹) -
        ((k-2)^2*(k-3)+(k-4)*(k-1)*(k-2))*(n*(n-1)*(n-2)*(n-3))⁻¹ +
        (3*(1+(k-2)*(k-1))+(k-2)^2*(k-3)+(k-4)*(k-1)*(k-2))*(1/n^10)
      < (9*k/10)*((n*(n-1))⁻¹ - 1/n^10) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n-2 := by linarith
  have hn3 : 0 < n-3 := by linarith
  have hd2 : 0 < n*(n-1) := mul_pos hn0 hn1
  have hd4 : 0 < n*(n-1)*(n-2)*(n-3) := by positivity
  have hn10 : 0 < n^10 := by positivity
  have hn2sq : 0 < n^2 := by positivity
  have hd4le : n*(n-1)*(n-2)*(n-3) ≤ n^4 := by
    calc
      _ ≤ n*n*n*n := by
        gcongr <;> linarith
      _ = _ := by ring
  have hpowers : n^4 ≤ n^10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbase : 0 ≤ (n*(n-1)*(n-2)*(n-3))⁻¹ - 1/n^10 := by
    have h := one_div_le_one_div_of_le hd4 (hd4le.trans hpowers)
    simpa only [one_div] using sub_nonneg.mpr h
  refine ⟨hbase, ?_⟩
  obtain ⟨hM, hJ, hH, hpoly, herr⟩ := scalar_estimates n k hn hk hkn
  let p := (n*(n-1))⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.mpr hd2.le
  have hid :
      3*(p + (k-2)*(k-1)*(n*(n-1)*(n-2))⁻¹) -
        ((k-2)^2*(k-3)+(k-4)*(k-1)*(k-2))*(n*(n-1)*(n-2)*(n-3))⁻¹ =
      p*(3*(1+(k-2)*(k-1)/(n-2)) -
        (k-2)^2*(k-3)/((n-2)*(n-3)) -
        (k-4)*(k-1)*(k-2)/((n-2)*(n-3))) := by
    dsimp [p]
    field_simp
    ring
  have hprincipal :
      3*(p + (k-2)*(k-1)*(n*(n-1)*(n-2))⁻¹) -
        ((k-2)^2*(k-3)+(k-4)*(k-1)*(k-2))*(n*(n-1)*(n-2)*(n-3))⁻¹
      ≤ p*(7*k/9+8) := by
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ hp0
    calc
      _ ≤ 3*(k^2/n+2)-2*(k^3/n^2-7/9) := by linarith only [hM, hJ, hH]
      _ = (3*k^2/n-2*k^3/n^2)+68/9 := by ring
      _ ≤ 7*k/9+8 := by linarith only [hpoly]
  have herror := mul_le_mul_of_nonneg_right herr (show 0 ≤ 1/n^10 by positivity)
  have hp : 1/n^2 ≤ p := by
    have hden : n*(n-1) ≤ n^2 := by nlinarith
    simpa only [p, one_div] using one_div_le_one_div_of_le hd2 hden
  have hgap : 4 < 9*k/10 - (7*k/9+8) := by linarith
  have hmargin : 4/n^2 < (9*k/10)*p - p*(7*k/9+8) := by
    have h := mul_lt_mul_of_pos_right hgap (inv_pos.mpr hd2)
    change 4/n^2 < (9*k/10)*(n*(n-1))⁻¹ - (n*(n-1))⁻¹*(7*k/9+8)
    have hp' : 4/n^2 ≤ 4*(n*(n-1))⁻¹ := by
      simpa only [p, mul_one_div] using
        mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 4 by norm_num)
    nlinarith only [hp', h]
  have hn13 : n ≤ n^3 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ n by linarith) 2
    nlinarith only [h, mul_nonneg (show 0 ≤ n-1 by linarith) (sq_nonneg n)]
  have hsmall : (5*n^3+9*k/10)*(1/n^10) < 4/n^2 := by
    have hnum : 5*n^3+9*k/10 ≤ 6*n^3 := by linarith
    have hn5 : 2 ≤ n^5 := by
      have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) (show 2 ≤ n by linarith) 5
      norm_num at h
      linarith
    have hlast : 6*n^3/n^10 < 4/n^2 := by
      apply (div_lt_div_iff₀ hn10 hn2sq).2
      have hpow : n^10 = (n^5)^2 := by ring
      have h : 6*n^5 < 4*n^10 := by rw [hpow]; nlinarith only [hn5]
      nlinarith only [h]
    calc
      _ ≤ 6*n^3/n^10 := by
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_right hnum (show 0 ≤ 1/n^10 by positivity)
      _ < _ := hlast
  dsimp only [p] at hprincipal hmargin
  nlinarith only [hprincipal, herror, hmargin, hsmall]

private theorem factorial_casts (n : ℕ) (hn : 4 ≤ n) :
    (n.descFactorial 2 : ℝ) = n*(n-1) ∧
    (n.descFactorial 3 : ℝ) = n*(n-1)*(n-2) ∧
    (n.descFactorial 4 : ℝ) = n*(n-1)*(n-2)*(n-3) := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
    Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub (Nat.zero_le n),
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  constructor
  · ring
  constructor <;> ring

/-- Accuracy for distinct prescriptions of at most four images forces an
actual sampled conjugator with anchored, nonidentity support contraction. -/
theorem exists_sampled_support_contraction {n : ℕ}
    [Group G] [Fintype I] [Nonempty I]
    (ρ : G →* Equiv.Perm (Fin n)) (s : I → G) (L : ℕ)
    (hn : 1000 ≤ n) (hacc : Accurate ρ s L (1/(n:ℝ)^10))
    (σ : Equiv.Perm (Fin n)) (hk : 100 < σ.support.card)
    (hkn : 3*σ.support.card ≤ n) (a c : Fin n)
    (ha : a ∈ σ.support) (hc : c ∉ σ.support) :
    ∃ w : Fin L → Bool × I,
      let g := ρ (wordEval s w)
      g a = a ∧ g (σ a) = c ∧ ⁅σ, g * σ * g⁻¹⁆ ≠ 1 ∧
        10 * ⁅σ, g * σ * g⁻¹⁆.support.card ≤ 9 * σ.support.card := by
  classical
  let k : ℝ := σ.support.card
  let ε : ℝ := 1/(n:ℝ)^10
  let p : ℝ := ((n:ℝ)*(n-1))⁻¹
  let C : ℝ := (k-2)*(k-1)
  let AJ : ℝ := (k-2)^2*(k-3)
  let AH : ℝ := (k-4)*(k-1)*(k-2)
  let q := wordExpectation s L (fun v => gate a (σ a) c (ρ v) 1)
  let EM := wordExpectation s L
    (fun v => gate a (σ a) c (ρ v) ((intersection σ (ρ v)).card : ℝ))
  let EJ := wordExpectation s L
    (fun v => gate a (σ a) c (ρ v) ((overlapJ σ (ρ v)).card : ℝ))
  let EH := wordExpectation s L
    (fun v => gate a (σ a) c (ρ v) ((overlapH σ (ρ v)).card : ℝ))
  have hnR : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hkR : 100 < k := by dsimp only [k]; exact_mod_cast hk
  have hknR : 3*k ≤ n := by dsimp only [k]; exact_mod_cast hkn
  have hk4 : 4 ≤ σ.support.card := by omega
  obtain ⟨hf2, hf3, hf4⟩ := factorial_casts n (by omega)
  have hba : σ a ≠ a := Equiv.Perm.mem_support.mp ha
  have hca : c ≠ a := by intro h; exact hc (h ▸ ha)
  have hqacc := hacc (anchors a (σ a) c) (by simp [anchors])
    (by simp [anchors, hba.symm]) (by simp [anchors, hca.symm])
  have hqp : |q-p| ≤ ε := by
    simpa only [probability, q, p, ε, gate, prescribes_anchors,
      show (anchors a (σ a) c).length = 2 from rfl, hf2] using hqacc
  have hqlo : p-ε ≤ q := by linarith [(abs_le.mp hqp).1]
  have hqhi : q ≤ p+ε := by linarith [(abs_le.mp hqp).2]
  obtain ⟨hbase, hstrict⟩ := scalar_contraction (n:ℝ) k hnR hkR hknR
  have hmHits := (hits_bounds ρ s L ε hacc (mFamily σ a) (mPairs a (σ a) c)
    3 (fun _ _ => rfl)
    (fun t ht => (m_valid σ a c ha hc t ht).1)
    (fun t ht => (m_valid σ a c ha hc t ht).2)).2
  have hjHits := (hits_bounds ρ s L ε hacc (jFamily σ a) (jPairs σ a c)
    4 (fun _ _ => rfl)
    (fun t ht => (j_valid σ a c ha hc t ht).1)
    (fun t ht => (j_valid σ a c ha hc t ht).2)).1
  have hhHits := (hits_bounds ρ s L ε hacc (hFamily σ a) (hPairs σ a c)
    4 (fun _ _ => rfl)
    (fun t ht => (h_valid σ a c ha hc t ht).1)
    (fun t ht => (h_valid σ a c ha hc t ht).2)).1
  rw [hf3] at hmHits
  rw [hf4] at hjHits hhHits
  obtain ⟨hCm, hCJ, hCH⟩ := family_cards σ a ha hk4
  have hsub1 : 1 ≤ σ.support.card := by omega
  have hsub2 : 2 ≤ σ.support.card := by omega
  have hsub3 : 3 ≤ σ.support.card := by omega
  have hCmR : ((mFamily σ a).card : ℝ) = C := by
    rw [hCm, Nat.cast_mul, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    norm_num only [Nat.cast_ofNat, Nat.cast_one]
    rfl
  have hCJR : AJ ≤ ((jFamily σ a).card : ℝ) := by
    have h : (((σ.support.card-2)^2*(σ.support.card-3) : ℕ) : ℝ) ≤
      ((jFamily σ a).card : ℝ) := by exact_mod_cast hCJ
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsub2,
      Nat.cast_sub hsub3, Nat.cast_ofNat, AJ, k] using h
  have hCHR : AH ≤ ((hFamily σ a).card : ℝ) := by
    have h : (((σ.support.card-4)*(σ.support.card-1)*(σ.support.card-2) : ℕ) : ℝ) ≤
      ((hFamily σ a).card : ℝ) := by exact_mod_cast hCH
    simpa only [Nat.cast_mul, Nat.cast_sub hk4, Nat.cast_sub hsub1,
      Nat.cast_sub hsub2, Nat.cast_ofNat, Nat.cast_one, AH, k] using h
  rw [hCmR] at hmHits
  have hEMeq : EM = q + wordExpectation s L
      (fun v => (hitCount (mFamily σ a) (mPairs a (σ a) c) (ρ v) : ℝ)) := by
    dsimp only [EM, q]
    rw [← wordExpectation_add]
    exact wordExpectation_congr s L (fun w => m_gated σ (ρ (wordEval s w)) a c ha hc)
  have hEM : EM ≤ p+C*((n:ℝ)*(n-1)*(n-2))⁻¹ + (1+C)*ε := by
    nlinarith only [hEMeq, hmHits, hqhi]
  have hEJ : AJ*(((n:ℝ)*(n-1)*(n-2)*(n-3))⁻¹-ε) ≤ EJ := by
    calc
      _ ≤ ((jFamily σ a).card : ℝ) *
          (((n:ℝ)*(n-1)*(n-2)*(n-3))⁻¹-ε) :=
        mul_le_mul_of_nonneg_right hCJR hbase
      _ ≤ _ := hjHits
      _ ≤ EJ := wordExpectation_mono s L (fun v => j_gated σ (ρ v) a c)
  have hEH : AH*(((n:ℝ)*(n-1)*(n-2)*(n-3))⁻¹-ε) ≤ EH := by
    calc
      _ ≤ ((hFamily σ a).card : ℝ) *
          (((n:ℝ)*(n-1)*(n-2)*(n-3))⁻¹-ε) :=
        mul_le_mul_of_nonneg_right hCHR hbase
      _ ≤ _ := hhHits
      _ ≤ EH := wordExpectation_mono s L (fun v => h_gated σ (ρ v) a c)
  have hscore_eq :
      wordExpectation s L (fun v => gate a (σ a) c (ρ v) (score σ (ρ v))) =
        3*EM-EJ-EH := by
    dsimp only [EM, EJ, EH]
    rw [← wordExpectation_smul, ← wordExpectation_sub, ← wordExpectation_sub]
    apply wordExpectation_congr
    intro w
    simp only [gate, score]
    split_ifs <;> ring
  have hscore :
      wordExpectation s L (fun v => gate a (σ a) c (ρ v) (score σ (ρ v))) <
        (9*k/10)*q := by
    rw [hscore_eq]
    have htq : (9*k/10)*(p-ε) ≤ (9*k/10)*q :=
      mul_le_mul_of_nonneg_left hqlo (by dsimp [k]; positivity)
    dsimp only [C, AJ, AH, p, ε] at hEM hEJ hEH htq
    nlinarith only [hEM, hEJ, hEH, hstrict, htq]
  have hex : ∃ w : Fin L → Bool × I,
      (ρ (wordEval s w) a = a ∧ ρ (wordEval s w) (σ a) = c) ∧
      10*⁅σ, ρ (wordEval s w)*σ*(ρ (wordEval s w))⁻¹⁆.support.card ≤
        9*σ.support.card := by
    by_contra hnone
    have hon : ∀ w : Fin L → Bool × I,
        gate a (σ a) c (ρ (wordEval s w)) (9*k/10) ≤
          gate a (σ a) c (ρ (wordEval s w)) (score σ (ρ (wordEval s w))) := by
      intro w
      by_cases hg : ρ (wordEval s w) a = a ∧ ρ (wordEval s w) (σ a) = c
      · simp only [gate, if_pos hg]
        have hfail : ¬ 10*⁅σ, ρ (wordEval s w)*σ*(ρ (wordEval s w))⁻¹⁆.support.card ≤
            9*σ.support.card := fun h => hnone ⟨w, hg, h⟩
        have hnlt : 9*σ.support.card <
            10*⁅σ, ρ (wordEval s w)*σ*(ρ (wordEval s w))⁻¹⁆.support.card :=
          Nat.lt_of_not_ge hfail
        have hr : 9*k <
            10*(⁅σ, ρ (wordEval s w)*σ*(ρ (wordEval s w))⁻¹⁆.support.card : ℝ) := by
          dsimp only [k]
          exact_mod_cast hnlt
        have hb := support_le_score σ (ρ (wordEval s w))
        linarith only [hr, hb]
      · simp only [gate, if_neg hg, le_refl]
    have hle := expectation_mono_on_words s L
      (F := fun v => gate a (σ a) c (ρ v) (9*k/10))
      (H := fun v => gate a (σ a) c (ρ v) (score σ (ρ v))) hon
    have hconst : wordExpectation s L (fun v => gate a (σ a) c (ρ v) (9*k/10)) =
        (9*k/10)*q := by
      dsimp only [q]
      rw [← wordExpectation_smul]
      apply wordExpectation_congr
      intro w
      simp only [gate]
      split_ifs <;> ring
    rw [hconst] at hle
    exact (not_lt_of_ge hle) hscore
  obtain ⟨w, hg, hcard⟩ := hex
  refine ⟨w, hg.1, hg.2, ?_, hcard⟩
  apply BabaiRefinedCommutator.conjugate_commutator_ne_one_of_anchor σ _ a ha hg.1
  simpa only [hg.2] using hc

end BabaiSupportMoments

-- Source module: BabaiSupportIteration
/-!
# Iterating a conditional support-compression step

This module supplies only the integer-potential iteration. Its one-step hypothesis
must be proved separately for the given permutation action and generating set.
All word bounds use actual expanded lists through `BabaiNormalizerEscape.ShortWord`.
No faithfulness hypothesis is needed, including when a nonidentity seed acts trivially.
-/

namespace BabaiSupportIteration

open BabaiNormalizerEscape

variable {G : Type*} [Group G] {n : ℕ}

/-- The concrete input required by the iteration: every nonidentity short word
with support between `101` and `n / 3` admits a `9 / 10` support reduction,
at expanded word cost `4 * L + 4 * N`. This is a hypothesis, not a mixing theorem. -/
def OneStepCompression (ρ : G →* Equiv.Perm (Fin n)) (S : Set G) (N : ℕ) : Prop :=
  ∀ (u : G) (L : ℕ), u ≠ 1 → ShortWord S u L →
    100 < (ρ u).support.card → 3 * (ρ u).support.card ≤ n →
    ∃ v : G, v ≠ 1 ∧ 10 * (ρ v).support.card ≤ 9 * (ρ u).support.card ∧
      ShortWord S v (4 * L + 4 * N)

/-- An entirely integer-valued potential absorbs the factor-four word growth. -/
theorem compression_potential {k j : ℕ} (hk : 100 < k) (hj : 10 * j ≤ 9 * k) :
    4 * (j + 1) ^ 20 ≤ (k + 1) ^ 20 := by
  have hratio : 11 * (j + 1) ≤ 10 * (k + 1) := by omega
  have hpower := Nat.pow_le_pow_left hratio 20
  have hnumeric : (4 : ℕ) * 10 ^ 20 ≤ 11 ^ 20 := by norm_num
  have hscaled :
      10 ^ 20 * (4 * (j + 1) ^ 20) ≤ 10 ^ 20 * (k + 1) ^ 20 := by
    calc
      10 ^ 20 * (4 * (j + 1) ^ 20) =
          (4 * 10 ^ 20) * (j + 1) ^ 20 := by ring
      _ ≤ 11 ^ 20 * (j + 1) ^ 20 := Nat.mul_le_mul_right _ hnumeric
      _ = (11 * (j + 1)) ^ 20 := (mul_pow _ _ _).symm
      _ ≤ (10 * (k + 1)) ^ 20 := hpower
      _ = 10 ^ 20 * (k + 1) ^ 20 := mul_pow _ _ _
  exact le_of_mul_le_mul_left hscaled (by norm_num)

/-- Strong induction on the actual support size compresses any admissible
nonidentity word to support at most `100`. The fixed cost `N` may be zero. -/
theorem compression_with_budget
    (ρ : G →* Equiv.Perm (Fin n)) (S : Set G) (N : ℕ)
    (hstep : OneStepCompression ρ S N)
    {u : G} {L : ℕ} (hu : u ≠ 1) (hword : ShortWord S u L)
    (hsmall : 3 * (ρ u).support.card ≤ n) :
    ∃ z : G, z ≠ 1 ∧ (ρ z).support.card ≤ 100 ∧
      ShortWord S z ((L + 2 * N) * ((ρ u).support.card + 1) ^ 20) := by
  suffices h : ∀ k : ℕ, ∀ (u : G) (L : ℕ),
      (ρ u).support.card = k → u ≠ 1 → ShortWord S u L → 3 * k ≤ n →
      ∃ z : G, z ≠ 1 ∧ (ρ z).support.card ≤ 100 ∧
        ShortWord S z ((L + 2 * N) * (k + 1) ^ 20) by
    exact h _ u L rfl hu hword hsmall
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro u L hk hu hword hsmall
      by_cases hstop : k ≤ 100
      · refine ⟨u, hu, by omega, hword.mono ?_⟩
        have hpotential : 1 ≤ (k + 1) ^ 20 :=
          one_le_pow_of_one_le' (by omega) _
        calc
          L ≤ L + 2 * N := Nat.le_add_right _ _
          _ = (L + 2 * N) * 1 := (Nat.mul_one _).symm
          _ ≤ (L + 2 * N) * (k + 1) ^ 20 := Nat.mul_le_mul_left _ hpotential
      · obtain ⟨v, hv, hsupport, hvword⟩ :=
          hstep u L hu hword (by omega) (by omega)
        have hvlt : (ρ v).support.card < k := by omega
        have hvsmall : 3 * (ρ v).support.card ≤ n := by omega
        obtain ⟨z, hz, hzsupport, hzword⟩ :=
          ih (ρ v).support.card hvlt v (4 * L + 4 * N) rfl hv hvword hvsmall
        refine ⟨z, hz, hzsupport, hzword.mono ?_⟩
        have hpotential : 4 * ((ρ v).support.card + 1) ^ 20 ≤ (k + 1) ^ 20 :=
          compression_potential (by omega) (by omega)
        calc
          (4 * L + 4 * N + 2 * N) * ((ρ v).support.card + 1) ^ 20 ≤
              (4 * (L + 2 * N)) * ((ρ v).support.card + 1) ^ 20 :=
            Nat.mul_le_mul_right _ (by omega)
          _ = (L + 2 * N) * (4 * ((ρ v).support.card + 1) ^ 20) := by ring
          _ ≤ (L + 2 * N) * (k + 1) ^ 20 := Nat.mul_le_mul_left _ hpotential

/-- The potential for a one-letter seed fits the prescribed exponent `100`. -/
theorem seed_budget_le {k : ℕ} (hn : 1000 ≤ n) (hk : 3 * k ≤ n) :
    (1 + 2 * n ^ 50) * (k + 1) ^ 20 ≤ n ^ 100 := by
  have hn2 : 2 ≤ n := by omega
  have hk1 : k + 1 ≤ n := by omega
  have hpositive : 1 ≤ n ^ 50 := one_le_pow_of_one_le' (by omega) _
  have hcoefficient : 1 + 2 * n ^ 50 ≤ 3 * n ^ 50 := by omega
  have hthree : 3 ≤ n ^ 30 := by
    calc
      3 ≤ (2 : ℕ) ^ 30 := by norm_num
      _ ≤ n ^ 30 := Nat.pow_le_pow_left hn2 _
  calc
    (1 + 2 * n ^ 50) * (k + 1) ^ 20 ≤ (3 * n ^ 50) * n ^ 20 :=
      Nat.mul_le_mul hcoefficient (Nat.pow_le_pow_left hk1 _)
    _ = 3 * n ^ 70 := by rw [mul_assoc, ← pow_add]
    _ ≤ n ^ 30 * n ^ 70 := Nat.mul_le_mul_right _ hthree
    _ = n ^ 100 := by rw [← pow_add]

/-- Conditional seed compression with the exact `n ^ 100` expanded-list bound.
The moment and mixing arguments still have to supply `hstep`; this theorem does
not assert that the one-step property holds for arbitrary actions. -/
theorem compress_seed_of_one_step
    (ρ : G →* Equiv.Perm (Fin n)) (S : Set G)
    (hn : 1000 ≤ n) (hstep : OneStepCompression ρ S (n ^ 50))
    {u₀ : G} (hseed : u₀ ∈ S) (hu₀ : u₀ ≠ 1)
    (hsmall : 3 * (ρ u₀).support.card ≤ n) :
    ∃ z : G, z ≠ 1 ∧ (ρ z).support.card ≤ 100 ∧ ShortWord S z (n ^ 100) := by
  obtain ⟨z, hz, hzsupport, hzword⟩ :=
    compression_with_budget ρ S (n ^ 50) hstep hu₀ (ShortWord.letter hseed) hsmall
  exact ⟨z, hz, hzsupport, hzword.mono (seed_budget_le hn hsmall)⟩

end BabaiSupportIteration

-- Source module: BabaiSupportCompression
/-!
# Polynomial compression of a one-third-support alternating seed

The common original-alphabet word law supplies the moment contraction at every
iteration. All costs count expanded symmetric words in the original generators.
This proves H2; producing the initial one-third-support seed is not asserted.
-/

namespace BabaiSupportCompression

open BabaiFiniteAverage BabaiNormalizerEscape
open scoped commutatorElement

variable {n : ℕ}

/-- Every admissible nonidentity alternating word has an actual contracting
commutator at expanded cost `4 * L + 4 * n ^ 50`. -/
theorem one_step_compression (hn : 1000 ≤ n)
    (S : Set (alternatingGroup (Fin n)))
    (hS : Subgroup.closure S = ⊤) :
    BabaiSupportIteration.OneStepCompression
      (alternatingGroup (Fin n)).subtype S (n ^ 50) := by
  classical
  obtain ⟨T, _, hne, _, hAccurate, hwords⟩ :=
    BabaiAlternatingWordMixing.exists_accurate_original_alphabet hn S hS
  let _ : Nonempty T := hne.to_subtype
  intro u L _ hword hk hkn
  change 100 < u.val.support.card at hk
  change 3 * u.val.support.card ≤ n at hkn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < u.val.support.card by omega)
  have houtside : ∃ c : Fin n, c ∉ u.val.support := by
    by_contra! h
    have hfull : u.val.support = Finset.univ := Finset.eq_univ_of_forall h
    have hcard : u.val.support.card = n := by rw [hfull]; simp
    omega
  obtain ⟨c, hc⟩ := houtside
  obtain ⟨w, _, _, hnonid, hcontract⟩ :=
    BabaiSupportMoments.exists_sampled_support_contraction
      (alternatingGroup (Fin n)).subtype
      (signedLetters (fun i : T => i.val)) (n ^ 50)
      hn hAccurate u.val hk hkn a c ha hc
  let g : alternatingGroup (Fin n) :=
    wordEval (signedLetters (fun i : T => i.val)) w
  let v : alternatingGroup (Fin n) := ⁅u, g * u * g⁻¹⁆
  have hvmap :
      (alternatingGroup (Fin n)).subtype v =
        ⁅u.val, (alternatingGroup (Fin n)).subtype g * u.val *
          ((alternatingGroup (Fin n)).subtype g)⁻¹⁆ := by
    simp only [v, commutatorElement_def, map_mul, map_inv]
    rfl
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv
    apply hnonid
    rw [← hvmap, hv, map_one]
  · rw [hvmap]
    exact hcontract
  · have hg : ShortWord S g (n ^ 50) := hwords w
    have hcost :=
      BabaiBalancedLocalization.shortWord_conjugate_commutator hword hword hg
    change ShortWord S ⁅u, g * u * g⁻¹⁆ (4 * L + 4 * n ^ 50)
    convert hcost using 1
    omega

/-- A nonidentity original generator supported on at most one third of the
points yields a nonidentity original symmetric word of support at most `100`. -/
theorem bounded_support_word (hn : 1000 ≤ n)
    (S : Set (alternatingGroup (Fin n)))
    (hS : Subgroup.closure S = ⊤)
    (g₀ : alternatingGroup (Fin n)) (hseed : g₀ ∈ S) (hg₀ : g₀ ≠ 1)
    (hsmall : 3 * (g₀ : Equiv.Perm (Fin n)).support.card ≤ n) :
    ∃ l : List (alternatingGroup (Fin n)),
      (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧
      l.length ≤ n ^ 100 ∧ l.prod ≠ 1 ∧
      (l.prod : Equiv.Perm (Fin n)).support.card ≤ 100 := by
  obtain ⟨z, hz, hzsupport, l, hlength, hletters, hprod⟩ :=
    BabaiSupportIteration.compress_seed_of_one_step
      (alternatingGroup (Fin n)).subtype S hn
      (one_step_compression hn S hS) hseed hg₀ hsmall
  exact ⟨l, hletters, hlength, hprod ▸ hz, hprod ▸ hzsupport⟩

/-- H2 with absolute witnesses `(K, C, N) = (100, 100, 1000)`, using actual
expanded lists in the original symmetric alphabet and no seed-existence claim. -/
theorem h2_polynomial_compression :
    ∃ K C N : ℕ, 1 ≤ K ∧
      ∀ n : ℕ, N ≤ n →
        ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
          (∃ g₀ ∈ S, g₀ ≠ 1 ∧
            3 * (g₀ : Equiv.Perm (Fin n)).support.card ≤ n) →
          ∃ l : List (alternatingGroup (Fin n)),
            (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧
            l.length ≤ n ^ C ∧ l.prod ≠ 1 ∧
            (l.prod : Equiv.Perm (Fin n)).support.card ≤ K := by
  refine ⟨100, 100, 1000, by omega, ?_⟩
  intro n hn S hS hseed
  obtain ⟨g₀, hg₀S, hg₀, hsmall⟩ := hseed
  exact bounded_support_word hn S hS g₀ hg₀S hg₀ hsmall

end BabaiSupportCompression

theorem OMA.solution :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1.H2 := by
  exact BabaiSupportCompression.h2_polynomial_compression
