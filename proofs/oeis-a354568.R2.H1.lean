import OMAReductions.R_oeis_a354568_R2

-- Step oeis-a354568.R2.H1
-- Credit: @dywsy21
-- Source: A. Merino, T. Mütze, Namrata (2023), arXiv:2212.03918

/-! # Hamilton cycles with at least three unmatched sites

We use the parenthesis permutation of Merino, Mütze and Namrata.
The joining argument below tracks just one shortest run. It allows
a cycle to be reversed and a destination edge to be used repeatedly.

* In `Factor`, a word x of weight k is sent to the word f x marking its
  matched closing brackets. The two words are disjoint. Each orbit
  preserves the number of runs of ones. Counting transitions over the
  orbit shows that each site is sometimes unmatched (`Factor.idle_time`).
* A shortest run of length m followed by a longer run gives a marker.
  Each time the marker is free to move, it advances m sites. Hence we
  can place a matched block of m ones and m zeros across the origin,
  with the half covering the origin determined by parity (`Factor.position`).
* At this block we remove the outermost pair. We put a pair back around
  a matched interval (`Middle.edit`), or use two of the three available
  unmatched sites and change a highest rise to a descent (`Tail.edit`).
  The second case joins along the edge at f x in reverse. In both cases
  the result has fewer runs of ones if m = 1, and otherwise the same
  number of runs and a run of length m - 1.
* The parity convention separates sources from destinations. When
  several edges attach at one destination, `Shorter.cross` proves the
  adjacencies needed to process them in order. The general lemma
  `joins` then gives a permutation preserving all the old connections
  and realizing a join from each eligible source.
* Inside any resulting cycle, minimize first the number of runs of
  ones and then the shortest run length of either bit. The local joins
  force a word with just one run of ones. Separate joins between these
  words connect all of them, so there is only one cycle (`finish`).
-/

namespace KneserCycles

open Equiv Equiv.Perm SimpleGraph OMA.S_oeis_a354568 OMA.R_oeis_a354568_R2

section Joining

variable {A : Type*}

lemma lift_cycles [Fintype A] [DecidableEq A] (f g : Perm A) (h : ∀ a, g.SameCycle a (f a)) :
    ∀ a b, f.SameCycle a b → g.SameCycle a b := by
  intro a b hab
  obtain ⟨i, -, -, rfl⟩ := SameCycle.exists_pow_eq f hab
  clear hab
  induction i with
  | zero => simpa using SameCycle.refl g a
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

/-- The edges of a cycle cover carry distinct labels. The permutation a
assigns each label the tail of its edge in the current orientation. -/
def EdgeAt (f a : Perm A) (i x y : A) : Prop :=
  (a i = x ∧ f (a i) = y) ∨ (a i = y ∧ f (a i) = x)

lemma EdgeAt.same {f a : Perm A} {i x y : A} (h : EdgeAt f a i x y) :
    f.SameCycle x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sameCycle_apply_right.mpr SameCycle.rfl
  · exact sameCycle_apply_left.mpr SameCycle.rfl

lemma EdgeAt.other {f a : Perm A} {i x y : A} (h : EdgeAt f a i x y) (e : a i = x) :
    f (a i) = y := by
  rcases h with h | h
  · exact h.2
  · exact h.2.trans (e.symm.trans h.1)

variable [Fintype A] [DecidableEq A]

lemma keep_edges (f a g b : Perm A)
    (h : ∀ i, EdgeAt g b i (a i) (f (a i))) :
    (∀ i x y, EdgeAt f a i x y → EdgeAt g b i x y) ∧
    (∀ u v, f.SameCycle u v ↔ g.SameCycle u v) ∧
    (∀ G : SimpleGraph A, (∀ u, G.Adj u (f u)) → ∀ u, G.Adj u (g u)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h i
    · exact Or.symm (h i)
  · have hf : ∀ u, g.SameCycle u (f u) := by
      intro u
      obtain ⟨i, rfl⟩ := a.surjective u
      exact (h i).same
    have hg : ∀ u, f.SameCycle u (g u) := by
      intro u
      obtain ⟨i, rfl⟩ := b.surjective u
      rcases h i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₂, h₁]
        exact sameCycle_apply_right.mpr SameCycle.rfl
      · rw [h₂, h₁]
        exact sameCycle_apply_left.mpr SameCycle.rfl
    exact fun u v => ⟨lift_cycles f g hf u v, lift_cycles g f hg u v⟩
  · intro G hf u
    obtain ⟨i, rfl⟩ := b.surjective u
    rcases h i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₂, h₁]
      exact hf _
    · rw [h₂, h₁]
      exact (hf _).symm

/-- Reorient just the cycle containing a given edge. -/
lemma turn_edge (f a : Perm A) (i x y : A) (e : EdgeAt f a i x y) :
    ∃ g b : Perm A, b i = x ∧
      (∀ j, EdgeAt g b j (a j) (f (a j))) ∧
      (∀ j, ¬ f.SameCycle x (a j) → b j = a j) := by
  classical
  rcases e with e | e
  · exact ⟨f, a, e.1, fun _ => Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  let c := f.cycleOf x
  let b := c * a
  let g := c⁻¹ * (f * c⁻¹)
  have hc : ∀ j, f.SameCycle x (a j) → c (a j) = f (a j) :=
    fun _ h => h.cycleOf_apply
  have hd : ∀ j, ¬ f.SameCycle x (a j) → c (a j) = a j :=
    fun _ h => cycleOf_apply_of_not_sameCycle h
  refine ⟨g, b, ?_, ?_, hd⟩
  · exact (hc i (by rw [← e.2]; exact sameCycle_apply_left.mpr SameCycle.rfl)).trans e.2
  · intro j
    have he : g (b j) = c⁻¹ (f (a j)) := by simp [g, b]
    by_cases h : f.SameCycle x (a j)
    · right
      exact ⟨hc j h, by rw [he, ← hc j h]; simp⟩
    · left
      refine ⟨hd j h, ?_⟩
      have h' : c (f (a j)) = f (a j) :=
        cycleOf_apply_of_not_sameCycle (fun he => h (sameCycle_apply_right.mp he))
      rw [he, Perm.inv_eq_iff_eq, h']

/-- Exchange two edges, reversing one of the cycles if necessary.
Every other edge retains its label. -/
lemma join_edges (G : SimpleGraph A) (f a : Perm A) (hf : ∀ u, G.Adj u (f u))
    {i j x y z w : A} (hi : EdgeAt f a i x y) (hj : EdgeAt f a j z w)
    (hne : ¬ f.SameCycle x z) (hx : G.Adj x w) (hz : G.Adj z y) :
    ∃ g b : Perm A, (∀ u, G.Adj u (g u)) ∧
      (∀ u v, f.SameCycle u v → g.SameCycle u v) ∧ g.SameCycle x z ∧
      EdgeAt g b j z y ∧
      ∀ k, k ≠ i → k ≠ j → ∀ u v, EdgeAt f a k u v → EdgeAt g b k u v := by
  obtain ⟨p, c, hc, hpc, -⟩ := turn_edge f a i x y hi
  obtain ⟨hk, hcy, hg⟩ := keep_edges f a p c hpc
  obtain ⟨q, b, hb, hqb, hfix⟩ := turn_edge p c j z w (hk _ _ _ hj)
  obtain ⟨hk', hcy', hg'⟩ := keep_edges p c q b hqb
  have hbi : b i = x := (hfix i (by
    rw [hc]
    exact fun he => hne ((hcy _ _).mpr he.symm))).trans hc
  have hq : ¬ q.SameCycle x z := fun he => hne ((hcy _ _).mpr ((hcy' _ _).mpr he))
  have hqx : q x = y := by
    have he := (hk' _ _ _ (hk _ _ _ hi)).other hbi
    rwa [hbi] at he
  have hqz : q z = w := by
    have he := (hk' _ _ _ (hk _ _ _ hj)).other hb
    rwa [hb] at he
  let g := q * swap x z
  have gx : g x = w := by simp [g, hqz]
  have gz : g z = y := by simp [g, hqx]
  have go : ∀ u, u ≠ x → u ≠ z → g u = q u := fun u h1 h2 => by
    simp [g, swap_apply_of_ne_of_ne h1 h2]
  refine ⟨g, b, ?_, ?_, sameCycle_mul_swap q x z hq z (Or.inr SameCycle.rfl),
    Or.inl ⟨hb, by rw [hb, gz]⟩, ?_⟩
  · intro u
    by_cases h₁ : u = x
    · rw [h₁, gx]
      exact hx
    by_cases h₂ : u = z
    · rw [h₂, gz]
      exact hz
    rw [go u h₁ h₂]
    exact hg' G (hg G hf) u
  · exact fun u v h => sameCycle_mul_swap_of_sameCycle q x z hq _ _
      ((hcy' _ _).mp ((hcy _ _).mp h))
  · intro k hki hkj u v h
    have e := go (b k) (hbi ▸ b.injective.ne hki) (hb ▸ b.injective.ne hkj)
    unfold EdgeAt
    rw [e]
    exact hk' _ _ _ (hk _ _ _ h)

structure Join (A : Type*) where
  dst : A
  l : A
  r : A
  order : ℕ

/-- Process the proposed joins in order. The edge at a destination d
keeps one endpoint d. Its other endpoint can change each time it is used. -/
lemma joins_aux (G : SimpleGraph A) (J : A → Join A) (S : Finset A)
    (f a : Perm A) (hf : ∀ u, G.Adj u (f u))
    (hSep : ∀ i ∈ S, (J i).dst ∉ S)
    (hSrc : ∀ i ∈ S, EdgeAt f a i (J i).l (J i).r)
    (hOrbit : ∀ i ∈ S, f.SameCycle i (J i).l)
    (hDst : ∀ i ∈ S, ∃ w, EdgeAt f a (J i).dst (J i).dst w ∧ G.Adj (J i).l w)
    (hAdj : ∀ i ∈ S, G.Adj (J i).dst (J i).r)
    (hOrd : ∀ i ∈ S, ∀ j ∈ S, (J i).dst = (J j).dst → (J i).order ≤ (J j).order →
      G.Adj (J j).l (J i).r) :
    ∃ g : Perm A, (∀ u, G.Adj u (g u)) ∧
      (∀ u v, f.SameCycle u v → g.SameCycle u v) ∧ ∀ i ∈ S, g.SameCycle i (J i).dst := by
  induction S using Finset.strongInductionOn generalizing f a with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S (fun i => (J i).order) hs
      obtain ⟨w, hw, haw⟩ := hDst i hi
      have hsub := Finset.erase_subset i S
      have hne : ∀ j ∈ S.erase i, j ≠ i ∧ j ≠ (J i).dst := by
        intro j hj
        exact ⟨(Finset.mem_erase.mp hj).1, fun h => hSep i hi (h ▸ hsub hj)⟩
      obtain ⟨p,b,hp,hc,hjoin,hsrc,hdst⟩ :
          ∃ p b : Perm A, (∀ u, G.Adj u (p u)) ∧
            (∀ u v, f.SameCycle u v → p.SameCycle u v) ∧ p.SameCycle (J i).l (J i).dst ∧
            (∀ j ∈ S.erase i, EdgeAt p b j (J j).l (J j).r) ∧
            (∀ j ∈ S.erase i, ∃ z, EdgeAt p b (J j).dst (J j).dst z ∧ G.Adj (J j).l z) := by
        by_cases h : f.SameCycle (J i).l (J i).dst
        · exact ⟨f, a, hf, fun _ _ => id, h, fun j hj => hSrc j (hsub hj),
            fun j hj => hDst j (hsub hj)⟩
        obtain ⟨p,b,hp,hc,hjoin,hd,hk⟩ :=
          join_edges G f a hf (hSrc i hi) hw h haw (hAdj i hi)
        refine ⟨p,b,hp,hc,hjoin,fun j hj => hk j (hne j hj).1 (hne j hj).2 _ _
          (hSrc j (hsub hj)), ?_⟩
        intro j hj
        by_cases he : (J i).dst = (J j).dst
        · exact ⟨_, he ▸ hd, hOrd i hi j (hsub hj) he (hmin j (hsub hj))⟩
        obtain ⟨z, hz, ha⟩ := hDst j (hsub hj)
        have hji : (J j).dst ≠ i := fun h => hSep j (hsub hj) (h ▸ hi)
        exact ⟨_, hk _ hji (Ne.symm he) _ _ hz, ha⟩
      obtain ⟨g, hg, hcg, hrest⟩ := ih (S.erase i) (Finset.erase_ssubset hi) p b hp
        (fun j hj h => hSep j (hsub hj) (hsub h)) hsrc
        (fun j hj => hc _ _ (hOrbit j (hsub hj))) hdst (fun j hj => hAdj j (hsub hj))
        (fun j hj k hk => hOrd j (hsub hj) k (hsub hk))
      refine ⟨g, hg, fun u v h => hcg _ _ (hc _ _ h), ?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        exact hcg _ _ ((hc _ _ (hOrbit i hi)).trans hjoin)
      exact hrest j (Finset.mem_erase.mpr ⟨hji,hj⟩)
    · exact ⟨f, hf, fun _ _ => id, fun i hi => (hs ⟨i, hi⟩).elim⟩

/-- A family of possible joins can have more than one proposal per source.
Select one such proposal at every available source. -/
lemma joins (G : SimpleGraph A) (f : Perm A) (hf : ∀ u, G.Adj u (f u))
    (R : A → Join A → Prop)
    (hSep : ∀ i t, R i t → ∀ s, ¬ R t.dst s)
    (hSrc : ∀ i t, R i t → EdgeAt f 1 i t.l t.r)
    (hAdj : ∀ i t, R i t → G.Adj t.l (f t.dst) ∧ G.Adj t.dst t.r)
    (hOrd : ∀ i t, R i t → ∀ j s, R j s → t.dst = s.dst → t.order ≤ s.order →
      G.Adj s.l t.r) :
    ∃ g : Perm A, (∀ u, G.Adj u (g u)) ∧
      (∀ u v, f.SameCycle u v → g.SameCycle u v) ∧
      ∀ i, (∃ t, R i t) → ∃ t, R i t ∧ g.SameCycle i t.dst := by
  classical
  let J (i : A) := if h : ∃ t, R i t then h.choose else (⟨i, i, f i, 0⟩ : Join A)
  let S := Finset.univ.filter fun i => ∃ t, R i t
  have hm : ∀ i, i ∈ S ↔ ∃ t, R i t := fun _ => by simp [S]
  have hr : ∀ i ∈ S, R i (J i) := by
    intro i hi
    have h := (hm i).mp hi
    rw [show J i = h.choose by simp [J,h]]
    exact h.choose_spec
  obtain ⟨g, hg, hcy, hcl⟩ := joins_aux G J S f 1 hf
    (fun i hi h => ((hm _).mp h).elim (fun s hs => hSep i _ (hr i hi) s hs))
    (fun i hi => hSrc _ _ (hr i hi))
    (by
      intro i hi
      rcases hSrc _ _ (hr i hi) with h | h
      · rw [← h.1]
        exact SameCycle.rfl
      · rw [← h.2]
        exact sameCycle_apply_right.mpr SameCycle.rfl)
    (fun i hi => ⟨_, Or.inl ⟨rfl, rfl⟩, (hAdj _ _ (hr i hi)).1⟩)
    (fun i hi => (hAdj _ _ (hr i hi)).2)
    (fun i hi j hj => hOrd i _ (hr i hi) j _ (hr j hj))
  exact ⟨g,hg,hcy,fun i h => ⟨J i, hr i ((hm i).mpr h), hcl i ((hm i).mpr h)⟩⟩

end Joining

/-! ## Cyclic binary words -/

abbrev Word := ℤ → ℤ
abbrev Period (n : ℕ) (u : Word) := Function.Periodic u (n : ℤ)
abbrev Vertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def Binary (u : Word) : Prop := ∀ i, 0 ≤ u i ∧ u i ≤ 1

def total (u : Word) (a : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, u (a + i)

def dot (i : ℤ) : Word := fun j => if j = i then 1 else 0

variable {n k : ℕ} {u v w : Word} {a b : ℤ}

lemma total_zero (u : Word) (a : ℤ) : total u a 0 = 0 := by simp [total]

lemma total_succ (u : Word) (a : ℤ) (n : ℕ) :
    total u a (n+1) = total u a n + u (a+n) := by
  simp only [total, Finset.sum_range_succ]

lemma total_succ' (u : Word) (a : ℤ) (n : ℕ) :
    total u a (n+1) = total u (a+1) n + u a := by
  unfold total
  rw [Finset.sum_range_succ']
  simp [add_comm, add_left_comm]

lemma total_congr (h : ∀ i, a ≤ i → i < a+n → u i = v i) :
    total u a n = total v a n := by
  exact Finset.sum_congr rfl fun i hi =>
    h _ (by omega) (by have := Finset.mem_range.mp hi; omega)

lemma total_le (h : ∀ i, a ≤ i → i < a+n → u i ≤ v i) :
    total u a n ≤ total v a n := by
  exact Finset.sum_le_sum fun i hi =>
    h _ (by omega) (by have := Finset.mem_range.mp hi; omega)

lemma total_shift (h : Period n u) (a b : ℤ) : total u a n = total u b n := by
  have step : ∀ i : ℤ, total u (i+1) n = total u i n := by
    intro i
    have e := total_succ u i n
    rw [total_succ', h i] at e
    omega
  refine Int.inductionOn' (motive := fun i => total u i n = total u b n) a b rfl ?_ ?_
  · intro i _ ih
    rw [step, ih]
  · intro i _ ih
    rw [← step (i-1), sub_add_cancel, ih]

lemma total_add (u v : Word) (a : ℤ) (n : ℕ) :
    total (fun i => u i + v i) a n = total u a n + total v a n :=
  Finset.sum_add_distrib

lemma total_sub (u v : Word) (a : ℤ) (n : ℕ) :
    total (fun i => u i - v i) a n = total u a n - total v a n :=
  Finset.sum_sub_distrib _ _

lemma total_const (x a : ℤ) (n : ℕ) :
    total (fun _ => x) a n = n*x := by simp [total]

lemma total_next (u : Word) (a : ℤ) (n : ℕ) :
    total (fun i => u (i+1)) a n = total u (a+1) n := by
  simp [total, add_comm, add_left_comm, add_assoc]

lemma total_dot (ha : a ≤ b) (hb : b < a+n) :
    total (dot b) a n = 1 := by
  have e : ∀ i : ℕ, dot b (a+i) = if i = (b-a).toNat then 1 else 0 := by
    intro i
    unfold dot
    split <;> split <;> omega
  simp only [total, e, Finset.sum_ite_eq', Finset.mem_range]
  simp [show (b-a).toNat < n by omega]

/-- Extend a word from a chosen interval of length n by periodicity. -/
def repeatAt (n : ℕ) (a : ℤ) (u : Word) : Word :=
  fun i => u (a + (i-a) % n)

lemma repeatAt_period (n : ℕ) (a : ℤ) (u : Word) : Period n (repeatAt n a u) := by
  intro i
  simp only [repeatAt, show i + n - a = i - a + n by omega, Int.add_emod_right]

lemma repeatAt_eq (u : Word) {i : ℤ} (hi : a ≤ i) (hi' : i < a+n) :
    repeatAt n a u i = u i := by
  simp [repeatAt, Int.emod_eq_of_lt (a:=i-a) (b:=n) (by omega) (by omega)]

lemma in_window [NeZero n] (a i : ℤ) :
    ∃ j : ℤ, a ≤ j ∧ j < a+n ∧ ∀ q : Word, Period n q →
      ∀ t : ℤ, q (i+t) = q (j+t) := by
  have hn : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨a+(i-a)%n, by have := Int.emod_nonneg (i-a) hn.ne'; omega,
    by have := Int.emod_lt_of_pos (i-a) hn; omega, ?_⟩
  intro q h t
  have he : i+t = a+(i-a)%n+t+((i-a)/n)*n := by
    have := Int.emod_add_mul_ediv (i-a) n
    rw [mul_comm] at this
    omega
  rw [he]
  simpa using (h.int_mul ((i-a)/n)) (a+(i-a)%n+t)

lemma on_period [NeZero n] (a i : ℤ) :
    ∃ j : ℤ, a ≤ j ∧ j < a+n ∧ ∀ q : Word, Period n q → q i = q j := by
  obtain ⟨j, h₁, h₂, h⟩ := in_window (n:=n) a i
  exact ⟨j,h₁,h₂,fun q hq => by simpa using h q hq 0⟩

lemma same_window [NeZero n] (hu : Period n u) (hv : Period n v)
    (h : ∀ i, a ≤ i → i < a+n → u i = v i) : u = v := by
  funext i
  obtain ⟨j, h₁, h₂, he⟩ := on_period (n:=n) a i
  rw [he _ hu, he _ hv, h j h₁ h₂]

section

open scoped Fin.CommRing
variable [NeZero n]

def bit (x : Vertex n k) : Word := fun i => if (i : Fin n) ∈ x.1 then 1 else 0

lemma bit_bin (x : Vertex n k) : Binary (bit x) := by
  intro i
  unfold bit
  split <;> omega

lemma bit_per (x : Vertex n k) : Period n (bit x) := by
  intro i
  simp [bit]

lemma bit_sum_aux (s : Finset (Fin n)) :
    total (fun i => if (i : Fin n) ∈ s then 1 else 0) 0 n = s.card := by
  simp only [total, zero_add, ← Fin.sum_univ_eq_sum_range]
  have e (i : Fin n) : (((i.val : ℕ) : ℤ) : Fin n) = i := by simp
  simp only [e, Finset.sum_boole]
  simp

lemma bit_sum (x : Vertex n k) (a : ℤ) : total (bit x) a n = k := by
  rw [total_shift (bit_per x) a 0]
  exact (bit_sum_aux _).trans (by rw [x.2])

lemma bit_ext {x y : Vertex n k} (e : bit x = bit y) : x = y := by
  ext i
  have h := congrFun e (i.val : ℤ)
  simp [bit] at h
  split_ifs at h <;> simp_all

lemma of_word (h : Period n u) (hu : Binary u) (hs : total u 0 n = k) :
    ∃ x : Vertex n k, bit x = u := by
  let s := Finset.univ.filter fun i : Fin n => u i.val = 1
  have e : (fun i : ℤ => if (i : Fin n) ∈ s then (1:ℤ) else 0) = u := by
    funext i
    have eq : u (((i : Fin n).val : ℕ) : ℤ) = u i := by
      have hn : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
      rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')]
      have ht : i % n + i / n * n = i := by rw [mul_comm, Int.emod_add_mul_ediv]
      simpa only [Int.cast_id, ht] using ((h.int_mul (i / n)) (i % n)).symm
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, eq]
    have := hu i
    split <;> omega
  have hc := bit_sum_aux s
  rw [e,hs] at hc
  exact ⟨⟨s, by omega⟩,e⟩

lemma adj_of_bits (hk : 1 ≤ k) {x y : Vertex n k}
    (h : ∀ i, bit x i + bit y i ≤ 1) : (kneser n k).Adj x y := by
  have hd : Disjoint x.val y.val := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simpa [bit,hi,hj] using h i.val
  simp only [kneser, fromRel_adj]
  refine ⟨?_, Or.inl hd⟩
  rintro rfl
  have he : x.val = ∅ := by simpa using hd
  have := x.property
  rw [he, Finset.card_empty] at this
  omega

end

/-! ## The cycle factor

H i counts waiting opening brackets just before i. X is the input,
Y is the set of matched closing brackets. An idle step leaves both
bits zero. The local conditions are symmetric under reversal of time
and exchange of the two words. -/

def Slot (x y h h' : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ 0 ≤ h ∧ 0 ≤ h' ∧ h' = h+x-y ∧ (h = 0 ∨ x+y = 1)

lemma slot_back {x y h h' : ℤ} (e : Slot x y h h') : Slot y x h' h := by
  unfold Slot at *
  omega

lemma slot_eq {x y h h' : ℤ} (e : Slot x y h h') :
    h' = max 0 (h+2*x-1) := by
  unfold Slot at e
  omega

lemma slot_make {x h h' : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (h0 : 0 ≤ h)
    (e : h' = max 0 (h+2*x-1)) : Slot x (h+x-h') h h' := by
  unfold Slot
  omega

structure Match (n : ℕ) (X Y H : Word) : Prop where
  input : Period n X
  output : Period n Y
  height : Period n H
  ok : ∀ i, Slot (X i) (Y i) (H i) (H (i+1))

variable {X Y Z H T : Word}

lemma Match.binary (e : Match n X Y H) : Binary X := fun i => by
  have h := e.ok i
  unfold Slot at h
  omega

lemma Match.out_bin (e : Match n X Y H) : Binary Y := fun i => by
  have h := e.ok i
  unfold Slot at h
  omega

lemma Match.nonneg (e : Match n X Y H) (i : ℤ) : 0 ≤ H i := (e.ok i).2.2.2.1

lemma Match.sum_eq (e : Match n X Y H) (a : ℤ) :
    total X a n = total Y a n := by
  have eq : (fun i => X i - Y i) = (fun i => H (i+1) - H i) := by
    funext i
    have h := e.ok i
    unfold Slot at h
    omega
  have he := congrArg (fun t => total t a n) eq
  change total (fun i => X i - Y i) a n = total (fun i => H (i+1)-H i) a n at he
  rw [total_sub, total_sub, total_next, total_shift e.height (a+1) a] at he
  omega

def excess (X : Word) : Word := fun i => 2*X i - 1

def before (X : Word) (i : ℤ) (d : ℕ) := total (excess X) (i-d) d

def load (n : ℕ) (X : Word) : Word := fun i =>
  (Finset.range (n+1)).sup' (by simp) (before X i)

lemma before_succ (X : Word) (i : ℤ) (d : ℕ) :
    before X (i+1) (d+1) = before X i d + 2*X i - 1 := by
  unfold before
  rw [total_succ, show i+1-↑(d+1 : ℕ) = i-d by omega, sub_add_cancel]
  simp only [excess]
  omega

lemma le_load (X : Word) (i : ℤ) {d : ℕ} (h : d ≤ n) : before X i d ≤ load n X i :=
  Finset.le_sup' (before X i) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

lemma nonneg_load (n : ℕ) (X : Word) (i : ℤ) : 0 ≤ load n X i := by
  simpa [before, total_zero] using le_load X i (Nat.zero_le n)

lemma load_attains (n : ℕ) (X : Word) (i : ℤ) :
    ∃ d ≤ n, load n X i = before X i d := by
  obtain ⟨d,hd,e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1)) (by simp) (before X i)
  exact ⟨d,Nat.le_of_lt_succ (Finset.mem_range.mp hd),e⟩

lemma load_period (h : Period n X) : Period n (load n X) := by
  intro i
  have e : before X (i+n) = before X i := by
    funext d
    unfold before
    rw [show i+n-d = i-d+n by omega]
    simp only [total,excess]
    apply Finset.sum_congr rfl
    intro j _
    rw [show i-d+n+j = i-d+j+n by omega, h]
  unfold load
  rw [e]

lemma load_step (h : Period n X) (hw : 2*total X 0 n < n) (i : ℤ) :
    load n X (i+1) = max 0 (load n X i + 2*X i - 1) := by
  apply le_antisymm
  · obtain ⟨d,hd,e⟩ := load_attains n X (i+1)
    rw [e]
    cases d with
    | zero => simp [before, total_zero]
    | succ d =>
      rw [before_succ]
      have := le_load X i (show d ≤ n by omega)
      omega
  · obtain ⟨d,hd,e⟩ := load_attains n X i
    have hl : d < n := by
      by_contra! he
      have ed : d = n := by omega
      subst d
      have eq : before X i n = 2 * total X (i-n) n - n := by
        simp [before, total, excess, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [total_shift h (i-n) 0] at eq
      have := nonneg_load n X i
      omega
    have := le_load X (i+1) (show d+1 ≤ n from hl)
    rw [before_succ] at this
    have := nonneg_load n X (i+1)
    omega

lemma match_exists (h : Period n X) (hx : Binary X) (hw : 2*total X 0 n < n) :
    ∃ Y H, Match n X Y H := by
  let H := load n X
  have hh : Period n H := load_period h
  refine ⟨fun i => H i + X i - H (i+1), H, h, ?_, hh, ?_⟩
  · intro i
    dsimp only
    rw [show i+n+1 = i+1+n by omega, h, hh, hh]
  · intro i
    exact slot_make (hx i) (nonneg_load _ _ _) (load_step h hw _)

def Idle (X Y : Word) (i : ℤ) : Prop := X i = 0 ∧ Y i = 0

lemma Match.idle (e : Match n X Y H) (hw : 2*total X 0 n < n) (a : ℤ) :
    ∃ i, a ≤ i ∧ i < a+n ∧ Idle X Y i := by
  by_contra! h
  have eq : total (fun _ => 1) a n ≤ total (fun i => X i + Y i) a n := by
    apply total_le
    intro i h₁ h₂
    have h' := h i h₁ h₂
    have hi := e.ok i
    unfold Slot at hi
    unfold Idle at h'
    omega
  rw [total_const, total_add, ← e.sum_eq, total_shift e.input a 0] at eq
  omega

lemma Match.idle_val (e : Match n X Y H) {i : ℤ} (h : Idle X Y i) :
    H i = 0 ∧ H (i+1) = 0 := by
  have ha := e.ok i
  unfold Slot at ha
  unfold Idle at h
  omega

lemma forward_bound (p : ℤ → Prop) (a b : ℤ) (hab : a ≤ b) (ha : p a)
    (h : ∀ i, a ≤ i → i < b → p i → p (i+1)) : p b := by
  have h' : ∀ i, a ≤ i → i ≤ b → p i := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base => exact fun _ => ha
    | succ i hi ih =>
      intro hi'
      exact h i hi (by omega) (ih (by omega))
  exact h' b hab le_rfl

lemma Match.bound (e : Match n X Y H) (e' : Match n X Z T)
    (hw : 2*total X 0 n < n) (a : ℤ) : H a ≤ T a := by
  obtain ⟨i, -, hi, h⟩ := e.idle hw (a-n)
  exact forward_bound (fun j => H j ≤ T j) i a (by omega)
    (by rw [(e.idle_val h).1]; exact e'.nonneg i) fun j _ _ hle => by
      rw [slot_eq (e.ok j), slot_eq (e'.ok j)]
      omega

lemma Match.out_eq (e : Match n X Y H) (e' : Match n X Z T)
    (hw : 2*total X 0 n < n) : Y = Z := by
  funext i
  have eh : H = T := funext fun j => le_antisymm (e.bound e' hw j) (e'.bound e hw j)
  subst T
  have h := e.ok i
  have h' := e'.ok i
  unfold Slot at h h'
  omega

lemma Match.back_bound (e : Match n X Y H) (e' : Match n Z Y T)
    (hw : 2*total X 0 n < n) (a : ℤ) : H a ≤ T a := by
  obtain ⟨i, hi, -, h⟩ := e.idle hw a
  by_contra! he
  have hgt := forward_bound (fun j => H j > T j) a i hi he fun j _ _ hj => by
    have h₁ := slot_eq (slot_back (e.ok j))
    have h₂ := slot_eq (slot_back (e'.ok j))
    omega
  have := e'.nonneg i
  have := e.idle_val h
  omega

lemma Match.in_eq (e : Match n X Y H) (e' : Match n Z Y T)
    (hw : 2*total X 0 n < n) : X = Z := by
  have hw' : 2*total Z 0 n < n := by rw [e'.sum_eq, ← e.sum_eq]; exact hw
  have eh : H = T := funext fun j =>
    le_antisymm (e.back_bound e' hw j) (e'.back_bound e hw' j)
  subst T
  funext i
  have h := e.ok i
  have h' := e'.ok i
  unfold Slot at h h'
  omega

section Factor
variable [NeZero n]

structure Factor (n k : ℕ) [NeZero n] where
  perm : Perm (Vertex n k)
  height : Vertex n k → Word
  step : ∀ x, Match n (bit x) (bit (perm x)) (height x)
  pos : 1 ≤ k
  slack : 2*k+3 ≤ n

lemma factor_exists (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) : Nonempty (Factor n k) := by
  have hs (x : Vertex n k) : 2*total (bit x) 0 n < n := by rw [bit_sum]; omega
  have ex (x : Vertex n k) : ∃ y : Vertex n k, ∃ H, Match n (bit x) (bit y) H := by
    obtain ⟨Y,H,e⟩ := match_exists (bit_per x) (bit_bin x) (hs x)
    obtain ⟨y, rfl⟩ := of_word e.output e.out_bin ((e.sum_eq 0).symm.trans (bit_sum x 0))
    exact ⟨_,_,e⟩
  choose g h he using ex
  have hinj : Function.Injective g := by
    intro x y hxy
    have hx := he x
    rw [hxy] at hx
    exact bit_ext (hx.in_eq (he y) (hs x))
  let f := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,rfl⟩)
  exact ⟨f,h,he,hk,hn⟩

variable (F : Factor n k)

lemma Factor.adj (x : Vertex n k) : (kneser n k).Adj x (F.perm x) :=
  adj_of_bits F.pos fun i => ((F.step x).ok i).2.2.1

lemma Factor.realize (h : Match n X Y H) (hs : total X a n = k) :
    ∃ x : Vertex n k, bit x = X ∧ bit (F.perm x) = Y := by
  obtain ⟨x,rfl⟩ := of_word h.input h.binary ((total_shift h.input 0 a).trans hs)
  exact ⟨x,rfl,(F.step x).out_eq h (by rw [bit_sum]; have := F.slack; omega)⟩

end Factor

/-- The interval form is convenient when replacing a few bits.
Only the initial and final heights have to agree. -/
lemma match_on [NeZero n] (he : H (a+n) = H a)
    (ho : ∀ i, a ≤ i → i < a+n → Slot (X i) (Y i) (H i) (H (i+1))) :
    Match n (repeatAt n a X) (repeatAt n a Y) (repeatAt n a H) := by
  refine ⟨repeatAt_period _ _ _, repeatAt_period _ _ _, repeatAt_period _ _ _, ?_⟩
  intro i
  obtain ⟨j, hj, hj', e⟩ := in_window (n:=n) a i
  have e₀ (q : Word) : repeatAt n a q i = q j := by
    simpa [repeatAt_eq q hj hj'] using e _ (repeatAt_period n a q) 0
  rw [e₀, e₀, e₀, e _ (repeatAt_period n a H) 1]
  by_cases h : j+1 < a+n
  · rw [repeatAt_eq H (by omega) h]
    exact ho _ hj hj'
  have he' : j+1 = a+n := by omega
  have eq : repeatAt n a H (j+1) = H (j+1) := by
    rw [he', repeatAt_period n a H a, repeatAt_eq H le_rfl (by omega), he]
  rw [eq]
  exact ho _ hj hj'

lemma Factor.realize_on [NeZero n] (F : Factor n k) (he : H (a+n) = H a)
    (ho : ∀ i, a ≤ i → i < a+n → Slot (X i) (Y i) (H i) (H (i+1)))
    (hw : total X a n = k) :
    ∃ x, (∀ i, a ≤ i → i < a+n → bit x i = X i) ∧
      (∀ i, a ≤ i → i < a+n → bit (F.perm x) i = Y i) := by
  have ht : total (repeatAt n a X) a n = k :=
    (total_congr fun _ hi hi' => repeatAt_eq X hi hi').trans hw
  obtain ⟨x,hx,hy⟩ := F.realize (match_on he ho) ht
  exact ⟨x,fun i hi hi' => (congrFun hx i).trans (repeatAt_eq X hi hi'),
    fun i hi hi' => (congrFun hy i).trans (repeatAt_eq Y hi hi')⟩

lemma adj_on [NeZero n] (hk : 1 ≤ k) {x y : Vertex n k} (a : ℤ)
    (h : ∀ i, a ≤ i → i < a+n → bit x i + bit y i ≤ 1) :
    (kneser n k).Adj x y := by
  apply adj_of_bits hk
  intro i
  obtain ⟨j, hj, hj', e⟩ := on_period (n:=n) a i
  rw [e _ (bit_per x), e _ (bit_per y)]
  exact h j hj hj'

/-! ## Runs and time averages -/

def falls (X : Word) : Word := fun i => max 0 (X i - X (i+1))

def rises (X : Word) : Word := fun i => max 0 (X (i+1) - X i)

def runs (n : ℕ) (X : Word) : ℤ := total (falls X) 0 n

lemma runs_nonneg (n : ℕ) (X : Word) : 0 ≤ runs n X :=
  by unfold runs total falls; apply Finset.sum_nonneg; exact fun _ _ => le_max_left _ _

lemma runs_at (h : Period n X) (a : ℤ) : total (falls X) a n = runs n X := by
  apply total_shift
  intro i
  simp only [falls, show i+n+1=i+1+n by omega, h i, h (i+1)]

lemma rise_sub_fall (X : Word) (i : ℤ) : rises X i - falls X i = X (i+1) - X i := by
  unfold rises falls
  omega

lemma Match.peaks (e : Match n X Y H) (i : ℤ) : falls X i = rises Y i := by
  have h := e.ok i
  have h' := e.ok (i+1)
  unfold Slot at h h'
  unfold falls rises
  omega

lemma Match.run_eq (e : Match n X Y H) : runs n X = runs n Y := by
  have hp : falls X = rises Y := funext e.peaks
  have he : (fun i => rises Y i - falls Y i) = (fun i => Y (i+1) - Y i) :=
    funext (rise_sub_fall Y)
  have h := congrArg (fun f => total f 0 n) he
  change total (fun i => rises Y i - falls Y i) 0 n = total (fun i => Y (i+1) - Y i) 0 n at h
  rw [total_sub,total_sub,total_next,total_shift e.output (0+1) 0] at h
  unfold runs
  rw [hp]
  omega

lemma cycle_property {A : Type*} [Fintype A] [DecidableEq A] (f : Perm A)
    {x y : A} (h : f.SameCycle x y) (P : A → Prop) (hx : P x)
    (hs : ∀ z, f.SameCycle x z → P z → P (f z)) : P y := by
  obtain ⟨j, -, -, rfl⟩ := SameCycle.exists_pow_eq f h
  clear h
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply]
    exact hs _ (SameCycle.rfl.pow_right) ih

section Orbits

variable [NeZero n] (F : Factor n k)

lemma Factor.cycle_runs {x y : Vertex n k} (h : F.perm.SameCycle x y) :
    runs n (bit x) = runs n (bit y) :=
  cycle_property F.perm h (fun z => runs n (bit x) = runs n (bit z)) rfl
    (fun z _ e => e.trans (F.step z).run_eq)

def orbitSet (x : Vertex n k) : Finset (Vertex n k) :=
  Finset.univ.filter fun y => F.perm.SameCycle x y

lemma mem_orbitSet {x y : Vertex n k} : y ∈ orbitSet F x ↔ F.perm.SameCycle x y := by
  simp [orbitSet]

lemma orbit_sum (x : Vertex n k) (g : Vertex n k → ℤ) :
    ∑ y ∈ orbitSet F x, g (F.perm y) = ∑ y ∈ orbitSet F x, g y := by
  refine Finset.sum_bijective F.perm F.perm.bijective ?_ (fun _ _ => rfl)
  exact fun y => by rw [mem_orbitSet, mem_orbitSet, sameCycle_apply_right]

/-- A fall in x becomes a rise in f x at the same place. Summing
around a cycle shows that the time spent occupied is independent
of the position. -/
lemma column_sum (x : Vertex n k) (i : ℤ) :
    ∑ y ∈ orbitSet F x, bit y (i+1) = ∑ y ∈ orbitSet F x, bit y i := by
  have h : ∑ y ∈ orbitSet F x, falls (bit y) i = ∑ y ∈ orbitSet F x, rises (bit y) i := by
    rw [← orbit_sum F x (fun y => rises (bit y) i)]
    exact Finset.sum_congr rfl fun y _ => (F.step y).peaks i
  have e := Finset.sum_congr (s₁ := orbitSet F x) rfl
    (fun y _ => rise_sub_fall (bit y) i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h] at e
  omega

lemma Factor.idle_time (x : Vertex n k) (i : ℤ) :
    ∃ y, F.perm.SameCycle x y ∧ Idle (bit y) (bit (F.perm y)) i := by
  by_contra! h
  let c : ℤ → ℤ := fun j => ∑ y ∈ orbitSet F x, bit y j
  have full : 2*c i = (orbitSet F x).card := by
    have e : ∑ y ∈ orbitSet F x, (bit y i + bit (F.perm y) i) =
        ∑ _y ∈ orbitSet F x, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hn := h y ((mem_orbitSet F).mp hy)
      have he := (F.step y).ok i
      unfold Slot at he
      unfold Idle at hn
      omega
    rw [Finset.sum_add_distrib, orbit_sum F x (fun y => bit y i)] at e
    simpa [two_mul, c] using e
  obtain ⟨j, hj, -, he⟩ := (F.step x).idle
    (by rw [bit_sum]; have := F.slack; omega) i
  have hjc : 2*c j = (orbitSet F x).card :=
    forward_bound (fun a => 2*c a = (orbitSet F x).card) i j hj full
      (fun b _ _ hb => by rwa [show c (b+1) = c b from column_sum F x b])
  have hlt : ∑ y ∈ orbitSet F x, (bit y j + bit (F.perm y) j) <
      ∑ _y ∈ orbitSet F x, (1:ℤ) := by
    apply Finset.sum_lt_sum
    · exact fun y _ => ((F.step y).ok j).2.2.1
    · exact ⟨x,(mem_orbitSet F).mpr SameCycle.rfl, by unfold Idle at he; omega⟩
  rw [Finset.sum_add_distrib, orbit_sum F x (fun y => bit y j)] at hlt
  have hl : 2*c j < (orbitSet F x).card := by simpa [two_mul, c] using hlt
  omega

end Orbits

/-! ## A marker on a shortest run

A marker records a run of length m followed by a strictly longer run.
The two possible polarities alternate while the marker is trapped.
Each time it becomes free, its next position is m places farther on. -/

def Block (X : Word) (a b c : ℤ) : Prop := ∀ i, a ≤ i → i < b → X i = c

def Change (X : Word) (a : ℤ) : Prop := X (a-1) ≠ X a

def Wide (X : Word) (m : ℤ) : Prop :=
  ∀ a b, Change X a → Change X b → a < b → a+m ≤ b

def Gap (X : Word) (m : ℤ) : Prop := ∃ a, Change X a ∧ Change X (a+m)

def Mark (X : Word) (m j c : ℤ) : Prop :=
  X (j-1) = 1-c ∧ Block X j (j+m) c ∧ Block X (j+m) (j+2*m+1) (1-c)

def Spot (X : Word) (m j : ℤ) : Prop := Mark X m j 1 ∨ Mark X m j 0

variable {m j c : ℤ}

lemma block_of_eq (_hab : a ≤ b)
    (h : ∀ i, a < i → i < b → X (i-1) = X i) : Block X a b (X a) := by
  intro i hi hi'
  apply forward_bound (fun k => X k = X a) a i hi rfl
  intro z hz hz' ih
  simpa using (h (z+1) (by omega) (by omega)).symm.trans (by simpa using ih)

lemma Wide.after (h : Wide X m) (hm : 0 < m) (e : Change X a) :
    Block X a (a+m) (X a) := by
  apply block_of_eq (by omega)
  intro i hi hi'
  by_contra ne
  exact hi'.not_ge (h a i e ne hi)

lemma Wide.before (h : Wide X m) (hm : 0 < m) (e : Change X a) :
    Block X (a-m) a (X (a-1)) := by
  have eq : Block X (a-m) a (X (a-m)) := by
    apply block_of_eq (by omega)
    intro i hi hi'
    by_contra ne
    have := h i a ne e hi'
    omega
  rw [eq (a-1) (by omega) (by omega)]
  exact eq

lemma gap_exists [NeZero n] (x : Vertex n k) (hk : 1 ≤ k) (hn : k < n) :
    ∃ m, 0 < m ∧ Gap (bit x) m := by
  have he : ∃ i, Change (bit x) i := by
    by_contra! h
    have hb := block_of_eq (X:=bit x) (a:=0) (b:=(n:ℤ)) (by omega)
      (fun i _ _ => not_not.mp (h i))
    have ht : total (bit x) 0 n = total (fun _ => bit x 0) 0 n :=
      total_congr fun i hi hi' => hb i hi (by omega)
    rw [bit_sum,total_const] at ht
    have h0 := bit_bin x 0
    rcases (show bit x 0 = 0 ∨ bit x 0 = 1 by omega) with e | e <;>
      rw [e] at ht <;> simp at ht <;> omega
  obtain ⟨i, hi⟩ := he
  refine ⟨n, by omega, i, hi, ?_⟩
  unfold Change
  rw [show i+n-1 = i-1+n by omega, bit_per x, bit_per x]
  exact hi

lemma Wide.flip (w : Wide X m) (hm : 0 < m) (hx : Binary X)
    (h : Change X a) (h' : Change X (a+m)) : X (a+m) = 1-X a := by
  have he := w.after hm h (a+m-1) (by omega) (by omega)
  have := hx a
  have := hx (a+m)
  unfold Change at h'
  omega

lemma total_translate (X : Word) (a d : ℤ) (n : ℕ) :
    total (fun i => X (i+d)) a n = total X (a+d) n := by
  simp only [total]
  apply Finset.sum_congr rfl
  intro i _
  rw [show a+i+d = a+d+i by omega]

lemma spot_exists (w : Wide X m) (hm : 0 < m) (hgap : Gap X m)
    (hx : Binary X) (hper : Period n X) (hk : 2*total X 0 n < n) :
    ∃ j, Spot X m j := by
  by_contra! h
  have chain (i : ℤ) (h1 : Change X i) (h2 : Change X (i+m)) :
      Change X (i+m+m) := by
    by_contra hn
    have he : X (i-1) = 1-X i := by
      have := hx i
      have := hx (i-1)
      unfold Change at h1
      omega
    have ho : X (i+m) = 1-X i := w.flip hm hx h1 h2
    have hf : Mark X m i (X i) := by
      refine ⟨he, w.after hm h1, ?_⟩
      intro z hz hz'
      rw [← ho]
      by_cases hlt : z < i+m+m
      · exact w.after hm h2 z hz hlt
      have ee : X (i+m+m-1) = X (i+m+m) := not_not.mp hn
      rw [show z = i+m+m by omega, ← ee]
      exact w.after hm h2 _ (by omega) (by omega)
    have := hx i
    apply h i
    rcases (show X i = 1 ∨ X i = 0 by omega) with e | e
    · exact Or.inl (e ▸ hf)
    · exact Or.inr (e ▸ hf)
  obtain ⟨a, ha, ha'⟩ := hgap
  have cover (i : ℤ) (hi : a ≤ i) :
      ∃ j, Change X j ∧ Change X (j+m) ∧ j ≤ i ∧ i < j+m := by
    apply forward_bound (fun t => ∃ j, Change X j ∧ Change X (j+m) ∧ j ≤ t ∧ t < j+m)
      a i hi ⟨a,ha,ha',le_rfl,by omega⟩
    rintro b _ _ ⟨j,hj,hj',hl,hr⟩
    by_cases he : b+1 < j+m
    · exact ⟨j,hj,hj',by omega,he⟩
    exact ⟨j+m,hj',chain j hj hj',by omega,by omega⟩
  have ht : total (fun i => X i + X (i+m)) a n = total (fun _ => 1) a n := by
    apply total_congr
    intro i hi _
    obtain ⟨j,hj,hj',hl,hr⟩ := cover i hi
    have := w.after hm hj i hl hr
    have := w.after hm hj' (i+m) (by omega) (by omega)
    have := w.flip hm hx hj hj'
    omega
  rw [total_add, total_translate, total_shift hper a 0, total_shift hper (a+m) 0,
    total_const] at ht
  omega

lemma Match.ones_height (e : Match n X Y H) (h : Block X a b 1) (i : ℤ)
    (hi : a ≤ i) (hi' : i ≤ b) : H i = H a + (i-a) := by
  apply forward_bound (fun j => H j = H a + (j-a)) a i hi (by omega)
  intro t ht ht' ih
  have hx := h t ht (by omega)
  have he := e.ok t
  unfold Slot at he
  omega

lemma Match.zeros_height (e : Match n X Y H) (h : Block X a b 0) (i : ℤ)
    (hi : a ≤ i) (hi' : i ≤ b) : H i = max 0 (H a - (i-a)) := by
  apply forward_bound (fun j => H j = max 0 (H a - (j-a))) a i hi
    (by have := e.nonneg a; omega)
  intro t ht ht' ih
  have hx := h t ht (by omega)
  have he := slot_eq (e.ok t)
  omega

lemma Match.ones_block (e : Match n X Y H) (h : Block X a b 1) : Block Y a b 0 := by
  intro i hi hi'
  have he := e.ok i
  have := h i hi hi'
  unfold Slot at he
  omega

lemma Match.zeros_block (e : Match n X Y H) (h : Block X a b 0)
    (hc : c ≤ b) (hl : c-a ≤ H a) : Block Y a c 1 := by
  intro i hi hi'
  have he := e.ok i
  have := h i hi (by omega)
  have := e.zeros_height h i hi (by omega)
  unfold Slot at he
  omega

lemma Match.after_idle (e : Match n X Y H) (w : Wide X m) (hm : 0 < m)
    (hi : Idle X Y a) : Block Y a (a+m+1) 0 := by
  intro i h₁ h₂
  apply forward_bound (fun j => Y j = 0) a i h₁ hi.2
  intro j hj hj' h0
  have hpk := e.peaks j
  have hy := e.out_bin (j+1)
  have hx := e.binary j
  have hx' := e.binary (j+1)
  unfold falls rises at hpk
  by_contra h
  have hc : Change X (j+1) := by
    unfold Change
    rw [add_sub_cancel_right]
    omega
  have := w.before hm hc a (by omega) (by omega)
  rw [add_sub_cancel_right] at this
  have := hi.1
  omega

lemma Match.open_mark (e : Match n X Y H) (w : Wide X m) (hm : 0 < m)
    (p : Mark X m j 1) (h : H j = 0) :
    Idle X Y (j+2*m) ∧ Mark Y m (j+m) 1 := by
  rcases p with ⟨_,hu,hd⟩
  norm_num at hd
  have hmax := e.ones_height hu (j+m) (by omega) le_rfl
  have h1 := e.zeros_block hd (c:=j+2*m) (by omega) (by omega)
  have hi : Idle X Y (j+2*m) := by
    have hh := e.zeros_height hd (j+2*m) (by omega) (by omega)
    have := e.ok (j+2*m)
    have := hd (j+2*m) (by omega) (by omega)
    unfold Slot at *
    unfold Idle
    omega
  refine ⟨hi, ?_, ?_, ?_⟩
  · have := e.ones_block hu (j+m-1) (by omega) (by omega)
    omega
  · rw [show j+m+m = j+2*m by omega]
    exact h1
  · intro i h₁ h₂
    have := e.after_idle w hm hi i (by omega) (by omega)
    omega

lemma Match.held_mark (e : Match n X Y H) (hm : 0 < m)
    (p : Mark X m j 1) (h : 0 < H j) : Mark Y m j 0 := by
  rcases p with ⟨hh,hu,hd⟩
  norm_num at hh hd
  have hmax := e.ones_height hu (j+m) (by omega) le_rfl
  refine ⟨?_,e.ones_block hu,?_⟩
  · have he := e.ok (j-1)
    rw [sub_add_cancel] at he
    unfold Slot at he
    omega
  · norm_num
    exact e.zeros_block hd le_rfl (by omega)

lemma Match.inverted_mark (e : Match n X Y H) (w : Wide X m) (hm : 0 < m)
    (p : Mark X m j 0) : Mark Y m j 1 := by
  rcases p with ⟨hh,hu,hd⟩
  norm_num at hh hd
  have hx := hu j le_rfl (by omega)
  have hprev := w.before hm (a:=j) (by unfold Change; omega)
  rw [hh] at hprev
  have hmax := e.ones_height hprev j (by omega) le_rfl
  have := e.nonneg (j-m)
  refine ⟨?_, e.zeros_block hu le_rfl (by omega), ?_⟩
  · have he := e.ok (j-1)
    unfold Slot at he
    omega
  · norm_num
    exact e.ones_block hd

lemma Match.move (e : Match n X Y H) (w : Wide X m) (hm : 0 < m) (p : Spot X m j) :
    (Mark X m j 1 ∧ H j = 0) ∨ (¬ Idle X Y j ∧ Spot Y m j) := by
  rcases p with h | h
  · by_cases hj : H j = 0
    · exact Or.inl ⟨h,hj⟩
    have := h.2.1 j le_rfl (by omega)
    have := e.nonneg j
    exact Or.inr ⟨fun he => by have := he.1; omega, Or.inr (e.held_mark hm h (by omega))⟩
  · have h' := e.inverted_mark w hm h
    have := h'.2.1 j le_rfl (by omega)
    exact Or.inr ⟨fun he => by have := he.2; omega, Or.inl h'⟩

def Positioned (m j : ℤ) : Prop :=
  j ≤ 0 ∧ 0 < j+2*m ∧ (0 < j+m ↔ m%2 = 0)

lemma mark_shift {j' : ℤ} (h : Mark X m j c)
    (he : ∀ t, X (j+t) = X (j'+t)) : Mark X m j' c := by
  have h' (i : ℤ) : X i = X (j+(i-j')) := by
    have := he (i-j')
    rw [show j'+(i-j')=i by omega] at this
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h' (j'-1),show j+(j'-1-j')=j-1 by omega,h.1]
  · intro i hi hi'
    rw [h' i]
    exact h.2.1 _ (by omega) (by omega)
  · intro i hi hi'
    rw [h' i]
    exact h.2.2 _ (by omega) (by omega)

lemma spot_origin [NeZero n] (h : Spot X m j) (hp : Period n X) (hm : 0 < m) :
    ∃ j' : ℤ, ∃ t : ℕ, Spot X m j' ∧ Positioned m (j'+t*m) := by
  obtain ⟨a, -, ha, he⟩ := in_window (n:=n) (-2*m-n) j
  let b := if m%2 = 0 then 0 else -m
  have hb : a ≤ b := by unfold b; split <;> omega
  refine ⟨a,((b-a)/m).toNat, ?_,?_⟩
  · exact h.imp (fun hh => mark_shift hh (he _ hp)) (fun hh => mark_shift hh (he _ hp))
  · rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hm.le)]
    have ht := Int.ediv_mul_le (b-a) hm.ne'
    have hu := Int.lt_ediv_add_one_mul_self (b-a) hm
    rw [add_mul,one_mul] at hu
    unfold Positioned
    unfold b at *
    split_ifs at * <;> omega

section Motion

variable [NeZero n] (F : Factor n k) {x : Vertex n k}

def Factor.WideOrbit (x : Vertex n k) (m : ℤ) : Prop :=
  ∀ y, F.perm.SameCycle x y → Wide (bit y) m

lemma Factor.open_at (h : F.WideOrbit x m) (hm : 0 < m)
    (hs : ∃ y, F.perm.SameCycle x y ∧ Spot (bit y) m j) :
    ∃ y, F.perm.SameCycle x y ∧ Mark (bit y) m j 1 ∧ F.height y j = 0 := by
  obtain ⟨y,hy,hs⟩ := hs
  by_contra hn
  have hmoves (z : Vertex n k) (hz : F.perm.SameCycle y z) (p : Spot (bit z) m j) :
      ¬ Idle (bit z) (bit (F.perm z)) j ∧ Spot (bit (F.perm z)) m j := by
    rcases (F.step z).move (h z (hy.trans hz)) hm p with h' | h'
    · exact (hn ⟨z,hy.trans hz,h'⟩).elim
    exact h'
  obtain ⟨z,hz,hid⟩ := F.idle_time y j
  have hp := cycle_property F.perm hz (fun t => Spot (bit t) m j) hs
    (fun t ht he => (hmoves t ht he).2)
  exact (hmoves z hz hp).1 hid

lemma Factor.position (h : F.WideOrbit x m) (hm : 0 < m)
    (hg : Gap (bit x) m) :
    ∃ y j, F.perm.SameCycle x y ∧ Positioned m j ∧ Mark (bit y) m j 1 ∧
      F.height y j = 0 := by
  obtain ⟨l,hl⟩ := spot_exists (h x SameCycle.rfl) hm hg (bit_bin x) (bit_per x)
    (by rw [bit_sum]; have := F.slack; omega)
  obtain ⟨a,t,ha,hpos⟩ := spot_origin hl (bit_per x) hm
  have step : ∀ d : ℕ, ∃ y, F.perm.SameCycle x y ∧ Spot (bit y) m (a+d*m) := by
    intro d
    induction d with
    | zero => exact ⟨x,SameCycle.rfl,by simpa using ha⟩
    | succ d ih =>
      obtain ⟨y, hy, hmark, h0⟩ := F.open_at h hm ih
      have hp := ((F.step y).open_mark (h y hy) hm hmark h0).2
      refine ⟨F.perm y, sameCycle_apply_right.mpr hy, Or.inl ?_⟩
      rwa [Nat.cast_succ,add_mul,one_mul,←add_assoc]
  obtain ⟨y,hy,hmark,h0⟩ := F.open_at h hm (step t)
  exact ⟨y,_,hy,hpos,hmark,h0⟩

end Motion

/-! ## Single runs

A terminal word consists of k consecutive ones. Its matched partner
starts k positions later. To connect all such orbits we will use
pairs of starts differing by k+1. -/

def bar (a b : ℤ) : Word := fun i => if a ≤ i ∧ i < b then 1 else 0

lemma total_bar {l r : ℤ} (hl : a ≤ l) (hr : r ≤ a+n) (he : l ≤ r) :
    total (bar l r) a n = r-l := by
  have h (i : ℕ) : bar l r (a+i) =
      (if i < (r-a).toNat then (1:ℤ) else 0) - (if i < (l-a).toNat then 1 else 0) := by
    unfold bar
    split_ifs <;> omega
  have eq (t : ℕ) (ht : t ≤ n) :
      ∑ i ∈ Finset.range n, (if i < t then (1:ℤ) else 0) = (t : ℤ) := by
    rw [Finset.sum_boole]
    have hh : (Finset.range n).filter (fun i => i < t) = Finset.range t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hh, Finset.card_range]
  simp only [total, h, Finset.sum_sub_distrib]
  rw [eq _ (by omega),eq _ (by omega)]
  omega

lemma runs_ge_two (hp : Period n X) {i t : ℤ} (hit : i < t) (ht : t < i+n)
    (hi : falls X i = 1) (ht' : falls X t = 1) :
    2 ≤ runs n X := by
  rw [← runs_at hp i]
  have e : total (fun z => dot i z + dot t z) i n = 2 := by
    rw [total_add,total_dot le_rfl (by omega), total_dot hit.le ht]
    norm_num
  rw [← e]
  apply total_le
  intro z _ _
  by_cases h₁ : z = i
  · subst z
    rw [hi]
    simp [dot,hit.ne]
  by_cases h₂ : z = t
  · subst z
    rw [ht']
    simp [dot,hit.ne']
  simp [dot,h₁,h₂,falls]

section Terminals

def terminal (n k : ℕ) (a : ℤ) : Word := repeatAt n a (bar a (a+k))

lemma terminal_on {i : ℤ} (hi : a ≤ i) (hi' : i < a+n) :
    terminal n k a i = bar a (a+k) i := repeatAt_eq _ hi hi'

lemma terminal_per (n k : ℕ) (a : ℤ) : Period n (terminal n k a) := repeatAt_period _ _ _

lemma terminal_shift (hn : 2*k ≤ n) {i : ℤ} (hi : a ≤ i) (hi' : i < a+n) :
    terminal n k (a+k) i = bar (a+k) (a+2*k) i := by
  by_cases h : a+k ≤ i
  · rw [terminal_on h (by omega), show a+↑k+↑k = a+2*(k:ℤ) by omega]
  rw [← terminal_per n k (a+k) i, terminal_on (by omega) (by omega)]
  unfold bar
  split_ifs <;> omega

lemma terminal_runs (hk : 1 ≤ k) (hn : k < n) (a : ℤ) :
    runs n (terminal n k a) = 1 := by
  rw [← runs_at (terminal_per n k a) a, ← total_dot
    (a:=a) (n:=n) (b:=a+k-1) (by omega) (by omega)]
  apply total_congr
  intro i hi hi'
  unfold falls dot
  rw [terminal_on hi hi']
  by_cases he : i+1 < a+n
  · rw [terminal_on (by omega) he]
    unfold bar
    split_ifs <;> omega
  rw [show i+1 = a+n by omega,terminal_per n k a a, terminal_on le_rfl (by omega)]
  unfold bar
  split_ifs <;> omega

lemma terminal_ne (hk : 1 ≤ k) (hn : k < n)
    (hab : a < b) (hba : b < a+n) : terminal n k a ≠ terminal n k b := by
  intro h
  have ht := congrFun h b
  have hu := congrFun h (b-1)
  rw [terminal_on hab.le hba, terminal_on le_rfl (by omega)] at ht
  rw [terminal_on (by omega) (by omega), ← terminal_per n k b (b-1),
    terminal_on (by omega) (by omega)] at hu
  unfold bar at ht hu
  split_ifs at ht hu <;> omega

variable [NeZero n] (F : Factor n k)
lemma terminal_exists (hn : k ≤ n) (a : ℤ) : ∃ x : Vertex n k, bit x = terminal n k a := by
  apply of_word (terminal_per _ _ _)
  · intro i
    unfold terminal repeatAt bar
    split <;> omega
  rw [total_shift (terminal_per n k a) 0 a,
    total_congr (fun i hi hi' => terminal_on (k:=k) hi hi'), total_bar le_rfl (by omega) (by omega)]
  omega

lemma Factor.terminal_next {x : Vertex n k} (h : bit x = terminal n k a) :
    bit (F.perm x) = terminal n k (a+k) := by
  let X := bar a (a+k)
  let Y := bar (a+k) (a+2*k)
  let H : Word := fun i => max 0 (min (i-a) (a+2*k-i))
  have hn := F.slack
  have hh : H (a+n) = H a := by unfold H; omega
  have hs : ∀ i, a ≤ i → i < a+n → Slot (X i) (Y i) (H i) (H (i+1)) := by
    intro i hi hi'
    unfold X Y H bar Slot
    split_ifs <;> omega
  have e := match_on hh hs
  have ex : repeatAt n a X = bit x := h.symm
  rw [ex] at e
  rw [(F.step x).out_eq e (by rw [bit_sum]; omega)]
  apply same_window (a:=a) (repeatAt_period _ _ _) (terminal_per n k _)
  intro i hi hi'
  rw [terminal_shift (by omega) hi hi', repeatAt_eq _ hi hi']

lemma terminal_skip (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) {x y : Vertex n k}
    (hx : bit x = terminal n k a) (hy : bit y = terminal n k (a+k+1)) :
    (kneser n k).Adj x y := by
  apply adj_on hk a
  intro i hi hi'
  rw [hx,hy,terminal_on hi hi']
  by_cases h : a+k+1 ≤ i
  · rw [terminal_on h (by omega)]
    unfold bar
    split_ifs <;> omega
  rw [← terminal_per n k (a+k+1) i, terminal_on (by omega) (by omega)]
  unfold bar
  split_ifs <;> omega

variable (t : ℤ → Vertex n k)

def TerminalJoin (i : Vertex n k) (p : Join (Vertex n k)) : Prop :=
  ∃ a : ℤ, 1-2*(k:ℤ) ≤ a ∧ a < -(k:ℤ) ∧ i = t a ∧
    p = ⟨t (a+k+1),F.perm i,i,0⟩

lemma next_start (a : ℤ) (ht : ∀ a, bit (t a) = terminal n k a) :
    F.perm (t a) = t (a+k) :=
  bit_ext ((F.terminal_next (ht a)).trans (ht _).symm)

lemma terminal_marked (ht : ∀ a, bit (t a) = terminal n k a)
    (ha : 1-2*(k:ℤ) ≤ a) (ha' : a ≤ 0) :
    ¬ Idle (bit (t a)) (bit (F.perm (t a))) 0 := by
  have := F.slack
  unfold Idle
  rw [F.terminal_next (ht a),ht a,terminal_on ha' (by omega),
    terminal_shift (by omega) ha' (by omega)]
  unfold bar
  split_ifs <;> omega

lemma terminal_unique (ht : ∀ a, bit (t a) = terminal n k a)
    (hk : 1 ≤ k) (hn : 2*k+3 ≤ n)
    (ha : 1-2*(k:ℤ) ≤ a) (ha' : a ≤ 0)
    (hb : 1-2*(k:ℤ) ≤ b) (hb' : b ≤ 0) (e : t a = t b) : a = b := by
  have he : terminal n k a = terminal n k b := (ht _).symm.trans ((congrArg bit e).trans (ht _))
  rcases lt_trichotomy a b with h | h | h
  · exact (terminal_ne hk (by omega : k < n) h (by omega) he).elim
  · exact h
  · exact (terminal_ne hk (by omega : k < n) h (by omega) he.symm).elim

lemma terminal_connected (ht : ∀ a, bit (t a) = terminal n k a)
    (g : Perm (Vertex n k)) (h : ∀ x, g.SameCycle x (F.perm x))
    (hjoin : ∀ a : ℤ, 1-2*(k:ℤ) ≤ a → a < -(k:ℤ) → g.SameCycle (t a) (t (a+k+1)))
    (i : ℤ) : g.SameCycle (t (1-2*(k:ℤ))) (t i) := by
  let r : ℤ := 1-2*(k:ℤ)
  have hp : (0:ℤ) < k := by have := F.pos; omega
  have step (a : ℤ) : g.SameCycle (t a) (t (a+k)) := by
    rw [← next_start F t a ht]
    exact h _
  have fill (j : ℤ) (hj : r ≤ j) (hj' : j < r+k) : g.SameCycle (t r) (t j) := by
    apply forward_bound (fun b => g.SameCycle (t r) (t b)) r j hj SameCycle.rfl
    intro b hb hb' ih
    have hh := hjoin b hb (by unfold r at *; omega)
    rw [show b+(k:ℤ)+1=b+1+k by omega] at hh
    exact (ih.trans hh).trans (step (b+1)).symm
  obtain ⟨j,hj,hj',e⟩ : ∃ j, r ≤ j ∧ j < r+k ∧ ∃ z : ℤ, i = j+z*k := by
    refine ⟨r+(i-r)%k,by have := Int.emod_nonneg (i-r) hp.ne'; omega,
      by have := Int.emod_lt_of_pos (i-r) hp; omega, (i-r)/k,?_⟩
    have := Int.emod_add_mul_ediv (i-r) k
    rw [mul_comm] at this
    omega
  obtain ⟨z,he⟩ := e
  have walk (q : ℤ) : g.SameCycle (t j) (t (j+q*k)) := by
    induction q using Int.induction_on with
    | zero => simpa using SameCycle.refl g (t j)
    | succ l ih =>
      rw [add_mul,one_mul,← add_assoc]
      exact ih.trans (step _)
    | pred l ih =>
      have hs := step (j+(-↑l-1)*(k:ℤ))
      rw [show j+(-↑l-1)*(k:ℤ)+k = j+(-↑l)*(k:ℤ) by ring] at hs
      exact ih.trans hs.symm
  rw [he]
  exact (fill j hj hj').trans (walk z)

end Terminals

/-! ## Where a join may attach

Keep position 0 fixed. A normal source has this position either
in an even run of opening brackets or in an odd run of closing
brackets. Removing the outer pair gives the opposite parities.
The new exposed run is bordered by idle steps. This also distinguishes
the destinations from the sources used for reversed joins. -/

def Through (X : Word) (a m : ℤ) : Prop :=
  a ≤ 0 ∧ 0 < a+m ∧ X (a-1) = 0 ∧ Block X a (a+m) 1 ∧ X (a+m) = 0

lemma Through.at_zero (h : Through X a m) : X 0 = 1 := h.2.2.2.1 _ h.1 h.2.1

lemma Through.unique {l : ℤ} (h₁ : Through X a m) (h₂ : Through X b l) :
    a = b ∧ m = l := by
  rcases h₁ with ⟨ha,he,hp,hv,hn⟩
  rcases h₂ with ⟨hb,he',hp',hv',hn'⟩
  rcases lt_trichotomy a b with hi | hi | hi
  · have := hv (b-1) (by omega) (by omega)
    omega
  · subst b
    rcases lt_trichotomy m l with hm | hm | hm
    · have := hv' (a+m) (by omega) (by omega)
      omega
    · exact ⟨rfl,hm⟩
    · have := hv (a+l) (by omega) (by omega)
      omega
  · have := hv' (a-1) (by omega) (by omega)
    omega

def Landing (X Y : Word) : Prop :=
  Idle X Y 0 ∨
  (∃ a m, Through X a m ∧ m%2 = 1 ∧ Y (a-1) = 0) ∨
  (∃ a m, Through Y a m ∧ m%2 = 0 ∧ X (a+m) = 0)

lemma not_land_left (e : Match n X Y H) (h : Through X a m)
    (ht : m%2 = 0 ∨ Y (a-1) = 1) : ¬ Landing X Y := by
  have ht0 := h.at_zero
  rintro (hid | ⟨b,l,hb,hodd,hy⟩ | ⟨b,l,hb,-,-⟩)
  · exact absurd hid.1 (by omega)
  · obtain ⟨rfl, rfl⟩ := h.unique hb
    omega
  · have := (e.ok 0).2.2.1
    have := hb.at_zero
    omega

lemma not_land_right (e : Match n X Y H) (h : Through Y a m)
    (ht : m%2 = 1 ∨ X (a+m) = 1) : ¬ Landing X Y := by
  have ht0 := h.at_zero
  rintro (hid | ⟨b,l,hb,-,-⟩ | ⟨b,l,hb,heven,hx⟩)
  · exact absurd hid.2 (by omega)
  · have := (e.ok 0).2.2.1
    have := hb.at_zero
    omega
  · obtain ⟨rfl,rfl⟩ := h.unique hb
    omega

lemma not_land_ending (e : Match n X Y H) (ha : 0 < a) (hb : Block Y 0 a 1)
    (he : X a = 1) : ¬ Landing X Y := by
  have h0 := hb 0 le_rfl ha
  rintro (hid | ⟨b,l,hc,-,-⟩ | ⟨b,l,hc,-,hx⟩)
  · exact absurd hid.2 (by omega)
  · have := (e.ok 0).2.2.1
    have := hc.at_zero
    omega
  · rcases hc with ⟨hl,hr,-,hw,hy⟩
    rcases lt_trichotomy (b+l) a with h | h | h
    · have := hb (b+l) hr.le h
      omega
    · rw [h] at hx
      omega
    · have := hw a (by omega) h
      have := (e.ok a).2.2.1
      omega

/-- An open shortest packet with marked position. -/
structure Packet (n : ℕ) (X Y H : Word) (m j : ℤ) : Prop where
  step : Match n X Y H
  pos : 0 < m
  width : Wide X m
  place : Positioned m j
  mark : Mark X m j 1
  free : H j = 0

namespace Packet

lemma up (p : Packet n X Y H m j) : Block X j (j+m) 1 := p.mark.2.1
lemma off (p : Packet n X Y H m j) : Block Y j (j+m) 0 := p.step.ones_block p.up
lemma zero (p : Packet n X Y H m j) : Block X (j+m) (j+2*m+1) 0 := by
  simpa using p.mark.2.2
lemma prev (p : Packet n X Y H m j) : X (j-1) = 0 := by simpa using p.mark.1
lemma idle (p : Packet n X Y H m j) : Idle X Y (j+2*m) :=
  (p.step.open_mark p.width p.pos p.mark p.free).1

lemma down (p : Packet n X Y H m j) : Block Y (j+m) (j+2*m) 1 := by
  have he := (p.step.open_mark p.width p.pos p.mark p.free).2.2.1
  rwa [show j+m+m=j+2*m by omega] at he

lemma len (p : Packet n X Y H m j) [NeZero n] : 2*m < n := by
  have hm := p.pos
  have hu := p.up j le_rfl (by omega)
  have h : Change X j := by unfold Change; rw [hu,p.prev]; decide
  have h' : Change X (j+n) := by
    unfold Change
    rw [show j+n-1=j-1+n by omega, p.step.input, p.step.input]
    exact h
  have hle := p.width j (j+n) h h' (by have := NeZero.pos n; omega)
  by_contra! hh
  have := p.zero (j+n) hle (by omega)
  rw [p.step.input,hu] at this
  omega

lemma high (p : Packet n X Y H m j) : H (j+m) = m := by
  have hm := p.pos
  have := p.step.ones_height p.up (j+m) (by omega) le_rfl
  rw [p.free] at this
  omega

lemma above (p : Packet n X Y H m j) {i : ℤ} (hi : j < i) (hi' : i < j+2*m) :
    0 < H i := by
  by_cases h : i ≤ j+m
  · rw [p.step.ones_height p.up i hi.le h,p.free]
    omega
  rw [p.step.zeros_height p.zero i (by omega) (by omega),p.high]
  omega

lemma not_land (p : Packet n X Y H m j) : ¬ Landing X Y := by
  have hm := p.pos
  rcases p.place with ⟨ha,hb,hh⟩
  by_cases h : 0 < j+m
  · exact not_land_left p.step (a:=j) (m:=m)
      ⟨ha,h,p.prev,p.up,p.zero _ le_rfl (by omega)⟩ (Or.inl (hh.mp h))
  have h' : Through Y (j+m) m := by
    rw [Through, show j+m+m = j+2*m by omega]
    exact ⟨by omega,hb,p.off _ (by omega) (by omega),p.down,p.idle.2⟩
  exact not_land_right p.step h' (Or.inl (by omega))

lemma reverse_not_land (p : Packet n X Y H m j) (e : Match n Y Z T)
    (h : m ≤ T j) : ¬ Landing Y Z := by
  have hm := p.pos
  rcases p.place with ⟨ha,hb,hh⟩
  have hd := e.zeros_block p.off (c:=j+m) le_rfl (by omega)
  by_cases h' : 0 < j+m
  · exact not_land_ending e h' (fun i hi hi' => hd i (by omega) hi')
      (p.down (j+m) le_rfl (by omega))
  have he : Through Y (j+m) m := by
    rw [Through, show j+m+m = j+2*m by omega]
    exact ⟨by omega,hb,p.off _ (by omega) (by omega),p.down,p.idle.2⟩
  exact not_land_left e he (Or.inr (hd _ (by omega) (by omega)))

end Packet

/-- The two idle sites created by stripping the outer matched pair.
The right one is the only site where the incoming edge can put a new
closing bracket. -/
structure Scar (X Y : Word) (m j : ℤ) : Prop where
  pos : 0 < m
  place : Positioned m j
  left : Idle X Y j
  right : Idle X Y (j+2*m-1)
  up : Block X (j+1) (j+m) 1
  down : Block Y (j+m) (j+2*m-1) 1

lemma Scar.middle (s : Scar X Y m j) {i : ℤ} (hi : j < i) (hi' : i < j+2*m-1) :
    ¬ Idle X Y i := by
  intro h
  unfold Idle at h
  by_cases ht : i < j+m
  · have := s.up i (by omega) ht
    omega
  have := s.down i (by omega) hi'
  omega

lemma Scar.pivot (s : Scar X Y m j) (h : Idle X Y 0) (he : 0 < j+2*m-1) :
    X 1 = 1 := by
  have hp := s.place
  have hj : j = 0 := by
    by_contra hn
    exact s.middle (by unfold Positioned at hp; omega) he h
  have := s.pos
  exact s.up 1 (by omega) (by unfold Positioned at hp; omega)

lemma Scar.landing (s : Scar X Y m j) (h : Match n X Y H) : Landing X Y := by
  rcases s.place with ⟨ha,hb,hh⟩
  by_cases hj : j = 0
  · subst j
    exact Or.inl s.left
  by_cases he : j+2*m-1 = 0
  · exact Or.inl (he ▸ s.right)
  by_cases ht : 0 < j+m
  · have hm : 2 ≤ m := by omega
    have hl := s.left
    have hr := s.down (j+m) le_rfl (by omega)
    have := h.ok (j+m)
    unfold Slot at this
    unfold Idle at hl
    refine Or.inr (Or.inl ⟨j+1,m-1,?_,by omega,?_⟩)
    · unfold Through
      rw [show j+1+(m-1)=j+m by omega,add_sub_cancel_right]
      exact ⟨by omega,ht,hl.1,s.up,by omega⟩
    rw [add_sub_cancel_right]
    exact hl.2
  · have hm : 2 ≤ m := by omega
    have hl := s.up (j+m-1) (by omega) (by omega)
    have hr := s.right
    have := h.ok (j+m-1)
    unfold Slot at this
    unfold Idle at hr
    refine Or.inr (Or.inr ⟨j+m,m-1,?_,by omega,?_⟩)
    · unfold Through
      rw [show j+m+(m-1)=j+2*m-1 by omega]
      exact ⟨by omega,by omega,by omega,s.down,hr.2⟩
    rw [show j+m+(m-1)=j+2*m-1 by omega]
    exact hr.1

lemma Scar.other_idle (s : Scar X Y m j) (h : Match n X Y H)
    (hs : 2*total X 0 n + 3 ≤ n) (hlen : 2*m < n) :
    ∃ i, j+2*m-1 < i ∧ i < j+n ∧ Idle X Y i := by
  by_contra! hn
  have hm := s.pos
  have e : total (fun _ => 1) j n ≤
      total (fun i => X i + Y i + dot j i + dot (j+2*m-1) i) j n := by
    apply total_le
    intro i hi hi'
    have hi0 := h.binary i
    have hi1 := h.out_bin i
    by_cases h0 : Idle X Y i
    · have hx : i = j ∨ i = j+2*m-1 := by
        by_contra! hne
        rcases lt_trichotomy i (j+2*m-1) with e | e | e
        · exact s.middle (by omega) e h0
        · exact hne.2 e
        exact hn i e hi' h0
      unfold dot
      split_ifs <;> omega
    · unfold Idle at h0
      unfold dot
      split_ifs <;> omega
  rw [total_const, total_add, total_add, total_add, total_dot le_rfl (by omega),
    total_dot (by omega) (by omega), ← h.sum_eq, total_shift h.input j 0] at e
  omega

lemma Scar.gap (s : Scar X Y m j) (h : Match n X Y H) (hm : 1 < m) :
    Gap X (m-1) := by
  have hl := s.left.1
  have ha := s.up (j+1) le_rfl (by omega)
  have hb := s.up (j+m-1) (by omega) (by omega)
  have hc := s.down (j+m) le_rfl (by omega)
  have := (h.ok (j+m)).2.2.1
  refine ⟨j+1, ?_, ?_⟩
  · unfold Change
    rw [add_sub_cancel_right]
    omega
  · rw [show j+1+(m-1) = j+m by omega]
    unfold Change
    omega

section Proposals
variable [NeZero n] (F : Factor n k) {q : Vertex n k}
  {p : Join (Vertex n k)}

abbrev countRuns (x : Vertex n k) := runs n (bit x)

/-- The local data needed to attach an edge to a lower ranked orbit.
An ordinary join uses the edge at x, a reversed join the edge at f x. -/
structure Shorter (q : Vertex n k) (p : Join (Vertex n k)) (m j : ℤ) : Prop where
  len : 2*m < n
  src : EdgeAt F.perm 1 q p.l p.r
  active : 2 ≤ countRuns q
  free : ¬ Landing (bit q) (bit (F.perm q))
  scar : Scar (bit p.dst) (bit (F.perm p.dst)) m j
  width : F.WideOrbit q m
  le : countRuns p.dst ≤ countRuns q
  unit : m = 1 → countRuns p.dst < countRuns q
  eq : 1 < m → countRuns p.dst = countRuns q
  order : p.order = if j+2*m-1 = 0 then 1 else 0
  disj : ∀ i, bit p.l i + bit (F.perm p.dst) i ≤ 1
  right : bit p.r (j+2*m-1) = 1
  only : ∀ i, j ≤ i → i < j+n → i ≠ j+2*m-1 →
    bit p.r i ≤ bit (F.perm p.dst) i
  late : j+2*m-1 = 0 → bit p.dst 1 = 1 →
    ∀ i, 0 < i → i < j+n → bit p.l i ≤ bit p.dst i

variable {F}

lemma Shorter.adj (h : Shorter F q p m j) :
    (kneser n k).Adj p.l (F.perm p.dst) ∧ (kneser n k).Adj p.dst p.r := by
  refine ⟨adj_of_bits F.pos h.disj, adj_on F.pos j ?_⟩
  intro i hi hi'
  by_cases he : i = j+2*m-1
  · subst i
    rw [h.scar.right.1,h.right]
    norm_num
  have := h.only i hi hi' he
  have := ((F.step p.dst).ok i).2.2.1
  omega

lemma Shorter.left (h : Shorter F q p m j) : bit p.l (j+2*m-1) = 0 := by
  have hr := h.right
  have hl := bit_bin p.l (j+2*m-1)
  have hq := ((F.step q).ok (j+2*m-1)).2.2.1
  rcases h.src with ⟨e,e'⟩ | ⟨e,e'⟩ <;> simp only [Perm.one_apply] at e e' <;>
    rw [e', e] at hq <;> omega

lemma Shorter.lands (h : Shorter F q p m j) :
    Landing (bit p.dst) (bit (F.perm p.dst)) :=
  h.scar.landing (F.step _)

lemma Shorter.dest_of_one (h : Shorter F q p m j) (he : countRuns p.dst = 1) :
    Idle (bit p.dst) (bit (F.perm p.dst)) 0 := by
  have hm : m = 1 := by
    have := h.active
    have := h.scar.pos
    by_contra ne
    have := h.eq (by omega)
    omega
  have hs := h.scar.place
  unfold Positioned at hs
  have hc : j+2*m-1 = 0 := by omega
  exact hc ▸ h.scar.right

/-- The next right endpoint of a scar is uniquely determined unless
position zero itself is idle. Process the joins ending there last. -/
lemma Shorter.cross_zero {q' : Vertex n k} {p' : Join (Vertex n k)} {m' j' : ℤ}
    (h : Shorter F q p m j) (h' : Shorter F q' p' m' j')
    (hd : p.dst = p'.dst) (ho : p.order ≤ p'.order) :
    bit p'.l (j+2*m-1) = 0 := by
  have s := h.scar
  rw [hd] at s
  have t := h'.scar
  have hs := s.place
  have ht := t.place
  unfold Positioned at hs ht
  by_cases he : j+2*m-1 = j'+2*m'-1
  · rw [he]
    exact h'.left
  rw [h.order, h'.order] at ho
  have hp : 0 < j+2*m-1 := by split_ifs at ho <;> omega
  have hz : j'+2*m'-1 = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne he with hh | hh
    · exact t.middle (by omega) hh s.right
    exact s.middle (by omega) hh t.right
  have hi : Idle (bit p'.dst) (bit (F.perm p'.dst)) 0 := hz ▸ t.right
  have hy := s.pivot hi hp
  obtain ⟨i,hi₁,hi₂,hi₃⟩ := t.other_idle (F.step _)
    (by rw [bit_sum]; have := F.slack; omega) h'.len
  have hb : j+2*m-1 ≤ i := by
    by_contra! hh
    exact s.middle (by omega) hh hi₃
  have := h'.late hz hy _ hp (by omega)
  have := s.right.1
  have := bit_bin p'.l (j+2*m-1)
  omega

lemma Shorter.cross {q' : Vertex n k} {p' : Join (Vertex n k)} {m' j' : ℤ}
    (h : Shorter F q p m j) (h' : Shorter F q' p' m' j')
    (hd : p.dst = p'.dst) (ho : p.order ≤ p'.order) :
    (kneser n k).Adj p'.l p.r := by
  apply adj_on F.pos j
  intro i hi hi'
  by_cases he : i = j+2*m-1
  · rw [he,h.cross_zero h' hd ho,h.right]
    norm_num
  have hh := h.only i hi hi' he
  rw [hd] at hh
  have := h'.disj i
  omega

end Proposals
/-! ## Combining the two types of joins -/

section Assembly

variable [NeZero n] (F : Factor n k) (t : ℤ → Vertex n k)

def Request (q : Vertex n k) (p : Join (Vertex n k)) : Prop :=
  TerminalJoin F t q p ∨ ∃ m j, Shorter F q p m j

lemma terminal_props (ht : ∀ a, bit (t a) = terminal n k a) {a : ℤ}
    (ha : 1-2*(k:ℤ) ≤ a) (ha' : a ≤ 0) :
    countRuns (t a) = 1 ∧ ¬ Idle (bit (t a)) (bit (F.perm (t a))) 0 := by
  refine ⟨?_, terminal_marked F t ht ha ha'⟩
  unfold countRuns
  rw [ht,terminal_runs F.pos (by have := F.slack; omega)]

lemma no_shorter_to_terminal (ht : ∀ a, bit (t a) = terminal n k a)
    {q : Vertex n k} {p : Join (Vertex n k)} (h : Shorter F q p m j)
    (ha : 1-2*(k:ℤ) ≤ a) (ha' : a ≤ 0) : p.dst ≠ t a := by
  intro he
  have hp := terminal_props F t ht ha ha'
  rw [← he] at hp
  exact hp.2 (h.dest_of_one hp.1)

lemma requests_separate (ht : ∀ a, bit (t a) = terminal n k a)
    (q : Vertex n k) (p : Join (Vertex n k)) (h : Request F t q p)
    (s : Join (Vertex n k)) : ¬ Request F t p.dst s := by
  have hk := F.pos
  have hn := F.slack
  intro hs
  rcases h with ⟨a,ha,hb,rfl,rfl⟩ | ⟨m,j,h⟩
  · rcases hs with ⟨b,hc,hd,he,-⟩ | ⟨m,j,hs⟩
    · change t (a+k+1) = t b at he
      have := terminal_unique t ht hk hn (a:=a+k+1) (by omega) (by omega) hc (by omega) he
      omega
    · have hle : 2 ≤ countRuns (t (a+k+1)) := hs.active
      rw [(terminal_props F t ht (a:=a+k+1) (by omega) (by omega)).1] at hle
      omega
  · rcases hs with ⟨b,hc,hd,he,-⟩ | ⟨m',j',hs⟩
    · exact no_shorter_to_terminal F t ht h hc (by omega) he
    exact hs.free h.lands

lemma terminal_adj (ht : ∀ a, bit (t a) = terminal n k a)
    {q : Vertex n k} {p : Join (Vertex n k)} (h : TerminalJoin F t q p) :
    (kneser n k).Adj p.l (F.perm p.dst) ∧ (kneser n k).Adj p.dst p.r := by
  rcases h with ⟨a,_,_,rfl,rfl⟩
  refine ⟨terminal_skip F.pos F.slack (F.terminal_next (ht a)) ?_,
    (terminal_skip F.pos F.slack (ht a) (ht (a+k+1))).symm⟩
  dsimp only
  rw [F.terminal_next (ht _),show a+(k:ℤ)+1+k = a+k+k+1 by omega]

lemma requests_cross (ht : ∀ a, bit (t a) = terminal n k a)
    (q : Vertex n k) (p : Join (Vertex n k)) (h : Request F t q p)
    (q' : Vertex n k) (s : Join (Vertex n k)) (h' : Request F t q' s)
    (hd : p.dst = s.dst) (ho : p.order ≤ s.order) :
    (kneser n k).Adj s.l p.r := by
  have hk := F.pos
  have hn := F.slack
  rcases h with ⟨a,ha,hb,rfl,rfl⟩ | ⟨m,j,h⟩
  · rcases h' with ⟨b,hc,hd',rfl,rfl⟩ | ⟨m,j,h'⟩
    · change t (a+k+1) = t (b+k+1) at hd
      have he := terminal_unique t ht hk hn (a:=a+k+1) (b:=b+k+1)
        (by omega) (by omega) (by omega) (by omega) hd
      obtain rfl : a = b := by omega
      exact (F.adj _).symm
    exact (no_shorter_to_terminal F t ht h' (a:=a+k+1) (by omega) (by omega) hd.symm).elim
  · rcases h' with ⟨b,hc,hd',rfl,rfl⟩ | ⟨m',j',h'⟩
    · exact (no_shorter_to_terminal F t ht h (a:=b+k+1) (by omega) (by omega) hd).elim
    exact h.cross h' hd ho

lemma assembly (ht : ∀ a, bit (t a) = terminal n k a) :
    ∃ g : Perm (Vertex n k), (∀ u, (kneser n k).Adj u (g u)) ∧
      (∀ u v, F.perm.SameCycle u v → g.SameCycle u v) ∧
      (∀ i, (∃ p, Request F t i p) → ∃ p, Request F t i p ∧ g.SameCycle i p.dst) := by
  refine joins _ _ F.adj (Request F t) (requests_separate F t ht) ?_ ?_
    (requests_cross F t ht)
  · rintro q p (⟨a,_,_,_,rfl⟩ | ⟨m,j,h⟩)
    · exact Or.inr ⟨rfl,rfl⟩
    exact h.src
  · rintro q p (h | ⟨m,j,h⟩)
    · exact terminal_adj F t ht h
    exact h.adj

lemma terminal_chain (ht : ∀ a, bit (t a) = terminal n k a)
    (g : Perm (Vertex n k))
    (hg : ∀ u v, F.perm.SameCycle u v → g.SameCycle u v)
    (hc : ∀ i, (∃ p, Request F t i p) → ∃ p, Request F t i p ∧ g.SameCycle i p.dst)
    (i : ℤ) : g.SameCycle (t (1-2*(k:ℤ))) (t i) := by
  apply terminal_connected F t ht g
    (fun x => hg _ _ (sameCycle_apply_right.mpr SameCycle.rfl))
  intro a ha ha'
  have hn := F.slack
  have hk := F.pos
  have h : ∃ p, Request F t (t a) p :=
    ⟨_,Or.inl ⟨a,ha,ha',rfl,rfl⟩⟩
  obtain ⟨p,hp,he⟩ := hc _ h
  rcases hp with ⟨b,hb,hb',hab,rfl⟩ | ⟨m,j,hj⟩
  · have e := terminal_unique t ht hk hn ha (by omega) hb (by omega) hab
    subst b
    exact he
  have hu := hj.active
  rw [(terminal_props F t ht ha (by omega)).1] at hu
  omega

/-- The two minimizations take place in a component of the final
permutation. In particular they apply simultaneously at every point
of an original orbit inside that component. -/
lemma finish (ht : ∀ a, bit (t a) = terminal n k a)
    (propose : ∀ (x : Vertex n k) (m j : ℤ),
      Packet n (bit x) (bit (F.perm x)) (F.height x) m j → F.WideOrbit x m →
      bit x = terminal n k j ∨ ∃ q p, F.perm.SameCycle x q ∧ Shorter F q p m j)
    (h3 : 3 ≤ Fintype.card (Vertex n k)) : (kneser n k).IsHamiltonian := by
  obtain ⟨g,hg,hc,hj⟩ := assembly F t ht
  have htall := terminal_chain F t ht g hc hj
  have hall (x : Vertex n k) : g.SameCycle x (t (1-2*(k:ℤ))) := by
    let own := fun y => g.SameCycle x y
    have old {u v : Vertex n k} (hu : own u) (he : F.perm.SameCycle u v) : own v :=
      (show g.SameCycle x u from hu).trans (hc _ _ he)
    obtain ⟨r,⟨z,hz,hr⟩,hmin⟩ := Int.exists_least_of_bdd
      (P:=fun r => ∃ z, own z ∧ countRuns z = r)
      ⟨0, by rintro _ ⟨u,_,rfl⟩; exact runs_nonneg _ _⟩
      ⟨_,x,SameCycle.rfl,rfl⟩
    have hlo (u : Vertex n k) (hu : own u) : r ≤ countRuns u := hmin _ ⟨u,hu,rfl⟩
    obtain ⟨l,hl,hl'⟩ := gap_exists z F.pos (by have := F.slack; omega)
    obtain ⟨m,⟨hm,u,hu,hru,hgu⟩,hsmall⟩ := Int.exists_least_of_bdd
      (P:=fun m => 0 < m ∧ ∃ u, own u ∧ countRuns u = r ∧ Gap (bit u) m)
      ⟨1, fun _ h => h.1⟩ ⟨l,hl,z,hz,hr,hl'⟩
    have hw : F.WideOrbit u m := by
      intro v he a b ha hb hab
      have hrv : countRuns v = r := (F.cycle_runs he).symm.trans hru
      have := hsmall (b-a) ⟨by omega,v,old hu he,hrv,a,ha,by rwa [add_sub_cancel]⟩
      omega
    obtain ⟨y,j,hy,hpos,hmark,h0⟩ := F.position hw hm hgu
    have hwy : F.WideOrbit y m := fun v he => hw v (hy.trans he)
    have hpacket : Packet n (bit y) (bit (F.perm y)) (F.height y) m j :=
      ⟨F.step y,hm,hw y hy,hpos,hmark,h0⟩
    rcases propose y m j hpacket hwy with he | ⟨q,p,hq,hp⟩
    · have he' := bit_ext (he.trans (ht j).symm)
      have htt := htall j
      rw [← he'] at htt
      exact (show g.SameCycle x y from old hu hy).trans htt.symm
    have heq := hy.trans hq
    have hxq : g.SameCycle x q := old hu heq
    have hrq : countRuns q = r := (F.cycle_runs heq).symm.trans hru
    obtain ⟨s,hs,hs'⟩ := hj q ⟨p,Or.inr ⟨m,j,hp⟩⟩
    have hsd : own s.dst := hxq.trans hs'
    rcases hs with ⟨a,ha,ha',he,_⟩ | ⟨b,l,hs⟩
    · have hq2 := hp.active
      rw [he, (terminal_props F t ht ha (by have := F.pos; omega)).1] at hq2
      omega
    have hr' : countRuns s.dst = r := le_antisymm (hs.le.trans_eq hrq) (hlo _ hsd)
    have hb : 1 < b := by
      have := hs.scar.pos
      by_contra! h'
      have := hs.unit (by omega)
      omega
    have hg' := hs.scar.gap (F.step _) hb
    have hmin' := hsmall (b-1) ⟨by omega,_,hsd,hr',hg'⟩
    obtain ⟨d,hd,hd'⟩ := hgu
    have := hs.width u heq.symm d (d+m) hd hd' (by omega)
    omega
  exact isHamiltonian_of_perm _ g (fun x y => (hall x).trans (hall y).symm) hg h3

end Assembly

/-! ## The two possible configurations after the marked packet -/

structure Middle (n : ℕ) (X Y : Word) (m j c d : ℤ) : Prop where
  start : j+2*m ≤ c
  gap : c+2 ≤ d
  stop : d < j+n
  left : Idle X Y c
  right : Idle X Y d
  full : ∀ i, c < i → i < d → X i + Y i = 1

structure Tail (n : ℕ) (X Y : Word) (m j b : ℤ) : Prop where
  gap : j+2*m+3 ≤ b
  stop : b < j+n
  idle : ∀ i, j+2*m ≤ i → i < b → Idle X Y i
  full : ∀ i, b ≤ i → i < j+n → X i + Y i = 1

variable {d : ℤ}

lemma Match.prev_idle (h : Match n X Y H) (hi : Idle X Y a) : X (a-1) = 0 := by
  have := (h.idle_val hi).1
  have ha := h.ok (a-1)
  rw [sub_add_cancel] at ha
  unfold Slot at ha
  omega

lemma Match.after_zero (h : Match n X Y H) (hh : H a = 0)
    (hf : X a + Y a = 1) : X a = 1 := by
  have he := h.ok a
  unfold Slot at he
  omega

lemma Match.occupied (h : Match n X Y H) (hi : ¬Idle X Y a) : X a + Y a = 1 := by
  have he := h.ok a
  unfold Slot at he
  unfold Idle at hi
  omega

lemma Packet.multiple [NeZero n] (p : Packet n X Y H m j)
    (hex : ∃ i, j+2*m ≤ i ∧ i < j+n ∧ X i = 1) : 2 ≤ runs n X := by
  obtain ⟨t,ht,ht',h1⟩ := hex
  obtain ⟨l,⟨hl,hl',hx⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun l => j+2*m ≤ l ∧ l < j+n ∧ X l = 1)
    ⟨j+n,fun _ h => h.2.1.le⟩ ⟨t,ht,ht',h1⟩
  have hlast : X (j+n-1) = 0 := by
    rw [show j+n-1=j-1+n by omega,p.step.input,p.prev]
  have he : X (l+1) = 0 := by
    have := p.step.binary (l+1)
    by_contra ne
    have hh : l+1 < j+n := by
      by_contra! h
      rw [show l=j+n-1 by omega] at hx
      omega
    have := hmax (l+1) ⟨by omega,hh,by omega⟩
    omega
  have hm := p.pos
  apply runs_ge_two p.step.input (i:=j+m-1) (t:=l) (by omega) (by omega)
  · have hu := p.up (j+m-1) (by omega) (by omega)
    have hv := p.zero (j+m) le_rfl (by omega)
    simp [falls,hu,hv]
  simp [falls,hx,he]

lemma Packet.single [NeZero n] (p : Packet n X Y H m j) (hw : total X j n = k)
    (hem : ¬∃ i, j+2*m ≤ i ∧ i < j+n ∧ X i = 1) :
    X = terminal n k j := by
  have hn := p.len
  have hm := p.pos
  have eq (i : ℤ) (hi : j ≤ i) (hi' : i < j+n) : X i = bar j (j+m) i := by
    unfold bar
    split
    · exact p.up _ hi (by omega)
    by_cases h : i < j+2*m
    · exact p.zero _ (by omega) (by omega)
    have := p.step.binary i
    by_contra h0
    exact hem ⟨i, by omega, hi',by omega⟩
  have he := total_congr eq
  rw [total_bar le_rfl (by omega) (by omega),hw] at he
  apply same_window (a:=j) p.step.input (terminal_per _ _ _)
  intro i hi hi'
  rw [terminal_on hi hi',eq i hi hi',show (k:ℤ)=m by omega]

lemma Packet.cases [NeZero n] (p : Packet n X Y H m j)
    (hs : 2*total X 0 n+3 ≤ n)
    (hex : ∃ i, j+2*m ≤ i ∧ i < j+n ∧ X i = 1) :
    (∃ c d, Middle n X Y m j c d) ∨ ∃ b, Tail n X Y m j b := by
  have hn := p.len
  have hm := p.pos
  obtain ⟨q,⟨hq,hq',h0⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun q => j+2*m ≤ q ∧ q < j+n ∧ Idle X Y q)
    ⟨j+n,fun _ h => h.2.1.le⟩ ⟨_,le_rfl,by omega,p.idle⟩
  by_cases h : ∀ i, j+2*m ≤ i → i ≤ q → Idle X Y i
  · right
    have full (i : ℤ) (hi : q+1 ≤ i) (hi' : i < j+n) : X i+Y i = 1 := by
      apply p.step.occupied
      intro hh
      have := hmax _ ⟨by omega,hi',hh⟩
      omega
    have ht : total (fun i => X i + Y i + bar (j+2*m) (q+1) i) j n =
        total (fun _ => 1) j n := by
      apply total_congr
      intro i hi hi'
      unfold bar
      split
      · have he := h i (by omega) (by omega)
        unfold Idle at he
        omega
      by_cases he : q+1 ≤ i
      · have := full i he hi'
        omega
      have := (p.step.ok i).2.2.1
      by_cases hx : i < j+m
      · have := p.up i hi hx
        have := p.step.out_bin i
        omega
      have := p.down i (by omega) (by omega)
      have := p.step.binary i
      omega
    rw [total_add,total_add,total_bar (by omega) (by omega) (by omega),
      ← p.step.sum_eq, total_shift p.step.input j 0, total_const] at ht
    obtain ⟨i,hi,hi',he⟩ := hex
    have hq'' : q < i := by
      by_contra! hc
      have := (h i hi hc).1
      omega
    exact ⟨q+1, by omega, by omega, fun i hi hu => h _ hi (by omega), full⟩
  · left
    push Not at h
    obtain ⟨i,hi,hi',he⟩ := h
    obtain ⟨c,⟨hc,hc',hc0⟩,hcmax⟩ := Int.exists_greatest_of_bdd
      (P:=fun c => j+2*m ≤ c ∧ c ≤ i ∧ Idle X Y c)
      ⟨i,fun _ h => h.2.1⟩ ⟨_,le_rfl,hi,p.idle⟩
    obtain ⟨d,⟨hd,hd',hd0⟩,hdmin⟩ := Int.exists_least_of_bdd
      (P:=fun d => i ≤ d ∧ d < j+n ∧ Idle X Y d)
      ⟨i,fun _ h => h.1⟩ ⟨q,hi',hq',h0⟩
    have hci : c ≠ i := by rintro rfl; exact he hc0
    have hdi : d ≠ i := by rintro rfl; exact he hd0
    refine ⟨c,d,hc,by omega,hd',hc0,hd0,?_⟩
    intro z hz hz'
    apply p.step.occupied
    intro he'
    by_cases hl : z ≤ i
    · have := hcmax z ⟨by omega,hl,he'⟩
      omega
    have := hdmin z ⟨by omega,by omega,he'⟩
    omega

/-! ## Local changes of matched words -/

lemma dot_eq {i a : ℤ} (e : i = a) : dot a i = 1 := if_pos e

lemma dot_ne {i a : ℤ} (e : i ≠ a) : dot a i = 0 := if_neg e

lemma bar_in {i a b : ℤ} (h₁ : a ≤ i) (h₂ : i < b) : bar a b i = 1 :=
  if_pos ⟨h₁,h₂⟩

lemma bar_out {i a b : ℤ} (h : i < a ∨ b ≤ i) : bar a b i = 0 :=
  if_neg (by omega)

lemma bar_delta {a b : ℤ} (h : a < b) (i : ℤ) :
    bar (a+1) (b+1) (i+1) = bar (a+1) (b+1) i + dot a i - dot b i := by
  unfold bar dot
  split_ifs <;> omega

lemma falls_erase (hx : X (a-1) = 0) (ha : X a = 1) (hr : 0 ≤ X (a+1)) :
    falls (fun i => X i - dot a i) =
      fun i => falls X i - dot a i * falls X a := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [falls, dot, ha]; omega
  by_cases he : i+1 = a
  · rw [show i = a-1 by omega]
    simp [falls, dot, hx, ha]
  simp [falls, dot_ne hi, dot_ne he]

lemma falls_grow (hl : X (a-1) = 0) (ha : X a = 0) (hr : X (a+1) = 1) :
    falls (fun i => X i + dot a i) = falls X := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [falls, dot, ha, hr]
  by_cases he : i+1 = a
  · rw [show i = a-1 by omega]
    simp [falls, dot, hl, ha]
  simp [falls, dot_ne hi, dot_ne he]

lemma falls_shrink (hl : X (a-1) = 1) (ha : X a = 1) (hr : X (a+1) = 0) :
    falls (fun i => X i - dot a i) =
      fun i => falls X i + dot (a-1) i - dot a i := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [falls, dot, ha, hr]; omega
  by_cases he : i+1 = a
  · rw [show i = a-1 by omega]
    simp [falls, dot, hl, ha]
  have hx : i ≠ a-1 := by omega
  simp [falls, dot_ne hi, dot_ne he, dot_ne hx]

lemma falls_window (hp : Period n X) (hv : Binary X) (hu : Binary u)
    (he : ∀ i, a ≤ i → i < a+n → X i = u i) (hl : u (a+n-1) = 0) :
    runs n X = total (falls u) a n := by
  rw [← runs_at hp a]
  apply total_congr
  intro i hi hi'
  unfold falls
  rw [he i hi hi']
  by_cases hb : i+1 < a+n
  · rw [he _ (by omega) hb]
  have hz : u i = 0 := by rwa [show i=a+n-1 by omega]
  have := hv (i+1)
  have := hu (i+1)
  omega

def cutH (H : Word) (j e : ℤ) : Word := fun i => H i - bar (j+1) (e+1) i
def eraseAt (X : Word) (j : ℤ) : Word := fun i => X i - dot j i
def addAt (X : Word) (j : ℤ) : Word := fun i => X i + dot j i

lemma trim_slot (p : Packet n X Y H m j) (i : ℤ) :
    Slot (eraseAt X j i) (eraseAt Y (j+2*m-1) i)
      (cutH H j (j+2*m-1) i) (cutH H j (j+2*m-1) (i+1)) := by
  let e := j+2*m-1
  have hm := p.pos
  have he : j < e := by unfold e; omega
  change Slot (eraseAt X j i) (eraseAt Y e i) (cutH H j e i) (cutH H j e (i+1))
  have h := p.step.ok i
  unfold cutH eraseAt
  rw [bar_delta he]
  unfold Slot at *
  rcases lt_trichotomy i j with hi | hi | hi
  · rw [dot_ne hi.ne, dot_ne (show i ≠ e by omega), bar_out (by omega)]
    omega
  · subst i
    have := p.up j le_rfl (by omega)
    have := p.free
    rw [dot_eq rfl, dot_ne he.ne, bar_out (by omega)]
    omega
  rw [dot_ne hi.ne']
  rcases lt_trichotomy i e with hi' | hi' | hi'
  · have : 0 < H i := p.above hi (by unfold e at hi'; omega)
    have : 0 < H (i+1) := p.above (by omega) (by unfold e at hi'; omega)
    rw [dot_ne hi'.ne, bar_in (by omega) (by omega)]
    omega
  · subst i
    have hy : Y e = 1 := p.down e (by unfold e; omega) (by unfold e; omega)
    have ht : H (e+1) = 0 := by
      rw [show e+1 = j+2*m by unfold e; omega]
      exact (p.step.idle_val p.idle).1
    rw [dot_eq rfl, bar_in (by omega) (by omega)]
    omega
  rw [dot_ne hi'.ne', bar_out (by omega)]
  omega

def liftH (H : Word) (c d : ℤ) : Word := fun i => H i + bar (c+1) (d+1) i

lemma wrap_slot (h : ∀ i, Slot (X i) (Y i) (H i) (H (i+1)))
    (hc : Idle X Y c) (hd : Idle X Y d) (hcd : c < d)
    (hf : ∀ i, c < i → i < d → X i + Y i = 1) (i : ℤ) :
    Slot (addAt X c i) (addAt Y d i) (liftH H c d i) (liftH H c d (i+1)) := by
  have he := h i
  unfold addAt liftH
  rw [bar_delta hcd]
  unfold Slot at he ⊢
  rcases lt_trichotomy i c with hi | hi | hi
  · rw [dot_ne hi.ne, dot_ne (show i ≠ d by omega), bar_out (by omega)]
    omega
  · subst i
    unfold Idle at hc
    rw [dot_eq rfl,dot_ne hcd.ne,bar_out (by omega)]
    omega
  rw [dot_ne hi.ne']
  rcases lt_trichotomy i d with hi' | hi' | hi'
  · have := hf _ hi hi'
    rw [dot_ne hi'.ne,bar_in (by omega) (by omega)]
    omega
  · subst i
    unfold Idle at hd
    rw [dot_eq rfl,bar_in (by omega) (by omega)]
    omega
  rw [dot_ne hi'.ne',bar_out (by omega)]
  omega

lemma raise_slot (h : ∀ i, Slot (X i) (Y i) (H i) (H (i+1)))
    (hc : Idle X Y c) (hc' : Idle X Y (c+1)) (hd : X d = 1) (hcd : c+1 < d)
    (hf : ∀ i, c+1 < i → i < d → X i + Y i = 1) (i : ℤ) :
    let X' := eraseAt (addAt (addAt X (c+1)) c) d
    let Y' := addAt Y d
    let H' := liftH (liftH H c d) (c+1) d
    Slot (X' i) (Y' i) (H' i) (H' (i+1)) := by
  have he := h i
  dsimp only [eraseAt,addAt,liftH]
  rw [bar_delta (show c < d by omega),bar_delta hcd]
  unfold Slot at he ⊢
  rcases lt_trichotomy i c with hi | hi | hi
  · rw [dot_ne hi.ne, dot_ne (show i ≠ c+1 by omega), dot_ne (show i ≠ d by omega),
      bar_out (by omega), bar_out (by omega)]
    omega
  · subst i
    unfold Idle at hc
    rw [dot_eq rfl,dot_ne (show c ≠ c+1 by omega),dot_ne (show c ≠ d by omega),
      bar_out (by omega),bar_out (by omega)]
    omega
  rw [dot_ne hi.ne']
  by_cases hi1 : i = c+1
  · subst i
    unfold Idle at hc'
    rw [dot_eq rfl,dot_ne hcd.ne,bar_in (by omega) (by omega),bar_out (by omega)]
    omega
  rw [dot_ne hi1]
  rcases lt_trichotomy i d with hi' | hi' | hi'
  · have := hf _ (by omega) hi'
    rw [dot_ne hi'.ne,bar_in (by omega) (by omega),bar_in (by omega) (by omega)]
    omega
  · subst i
    rw [dot_eq rfl,bar_in (by omega) (by omega),bar_in (by omega) (by omega)]
    omega
  rw [dot_ne hi'.ne',bar_out (by omega),bar_out (by omega)]
  omega

/-- Both changes erase an opening at j and its closing at j+2m-1.
The replacement closing is at d. The modified input and height are
u and v on the interval from j up to but excluding j+n. -/
structure Edit (n : ℕ) (X Y : Word) (m j d : ℤ) (u v : Word) : Prop where
  low : j+2*m < d
  high : d < j+n
  slot : ∀ i, Slot (u i) (addAt (eraseAt Y (j+2*m-1)) d i) (v i) (v (i+1))
  loop : v (j+n) = v j
  weight : total u j n = total X j n
  last : u (j+n-1) = 0
  first : ∀ i, j ≤ i → i < j+2*m → u i = eraseAt X j i
  peaks : total (falls u) j n = total (falls (eraseAt X j)) j n

lemma Packet.last (p : Packet n X Y H m j) : X (j+n-1) = 0 := by
  rw [show j+n-1=j-1+n by omega,p.step.input,p.prev]

lemma Packet.first_falls [NeZero n] (p : Packet n X Y H m j) :
    total (falls (eraseAt X j)) j n = runs n X - falls X j := by
  have hm := p.pos
  have hn := p.len
  unfold eraseAt
  rw [falls_erase p.prev (p.up j le_rfl (by omega)) (p.step.binary _).1,total_sub,
    runs_at p.step.input]
  have ht : total (fun i => dot j i * falls X j) j n = total (dot j) j n * falls X j := by
    simp only [total,Finset.sum_mul]
  rw [ht,total_dot le_rfl (by omega),one_mul]

lemma Packet.delta (p : Packet n X Y H m j) :
    0 ≤ falls X j ∧ (m = 1 → falls X j = 1) ∧ (1 < m → falls X j = 0) := by
  have hm := p.pos
  unfold falls
  rw [p.up _ le_rfl (by omega)]
  refine ⟨le_max_left _ _,?_,?_⟩
  · intro he
    rw [p.zero (j+1) (by omega) (by omega)]
    decide
  intro h
  rw [p.up (j+1) (by omega) (by omega)]
  decide

lemma Edit.binary (e : Edit n X Y m j d u v) : Binary u := by
  intro i
  have := e.slot i
  unfold Slot at this
  omega

lemma Edit.scar [NeZero n] (e : Edit n X Y m j d u v) (p : Packet n X Y H m j)
    {A B : Word} (ha : ∀ i, j ≤ i → i < j+n → A i = u i)
    (hb : ∀ i, j ≤ i → i < j+n → B i = addAt (eraseAt Y (j+2*m-1)) d i) :
    Scar A B m j := by
  have hm := p.pos
  have hn := p.len
  have hd := e.low
  have h₁ (i : ℤ) (hi : j ≤ i) (hi' : i < j+2*m) : A i = X i - dot j i :=
    (ha _ hi (by omega)).trans (e.first _ hi hi')
  have h₂ (i : ℤ) (hi : j ≤ i) (hi' : i < j+2*m) :
      B i = Y i - dot (j+2*m-1) i := by
    rw [hb i hi (by omega)]
    unfold addAt eraseAt
    rw [dot_ne (show i ≠ d by omega),add_zero]
  refine ⟨hm,p.place,?_,?_,?_,?_⟩
  · unfold Idle
    rw [h₁ _ le_rfl (by omega),h₂ _ le_rfl (by omega),
      p.up j le_rfl (by omega),p.off j le_rfl (by omega),dot_eq rfl,dot_ne (by omega)]
    norm_num
  · unfold Idle
    rw [h₁ _ (by omega) (by omega),h₂ _ (by omega) (by omega),
      p.zero _ (by omega) (by omega),p.down _ (by omega) (by omega),
      dot_ne (by omega),dot_eq rfl]
    norm_num
  · intro i hi hi'
    rw [h₁ _ (by omega) (by omega),p.up _ (by omega) hi',dot_ne (by omega)]
    norm_num
  intro i hi hi'
  rw [h₂ _ (by omega) (by omega),p.down _ hi (by omega),dot_ne (by omega)]
  norm_num

lemma cut_loop (p : Packet n X Y H m j) (hn : 2*m < n) :
    cutH H j (j+2*m-1) (j+n) = cutH H j (j+2*m-1) j := by
  unfold cutH
  rw [p.step.height, bar_out (by omega),bar_out (by omega)]

lemma lift_loop (h : H (j+n) = H j) (hc : j ≤ c) (hd : d < j+n) :
    liftH H c d (j+n) = liftH H c d j := by
  unfold liftH
  rw [h,bar_out (by omega),bar_out (by omega)]

lemma Packet.trim_idle (p : Packet n X Y H m j) (hi : j+2*m ≤ a) (ha : Idle X Y a) :
    Idle (eraseAt X j) (eraseAt Y (j+2*m-1)) a := by
  have hm := p.pos
  unfold Idle eraseAt
  rw [dot_ne (show a ≠ j by omega),dot_ne (show a ≠ j+2*m-1 by omega)]
  simpa [Idle] using ha

lemma Packet.trim_full (p : Packet n X Y H m j) (hi : j+2*m ≤ a) (ha : X a + Y a = 1) :
    eraseAt X j a + eraseAt Y (j+2*m-1) a = 1 := by
  have hm := p.pos
  unfold eraseAt
  rw [dot_ne (show a ≠ j by omega),dot_ne (show a ≠ j+2*m-1 by omega)]
  omega

/-- Enclose the matched word between two idle sites in a new pair. -/
lemma Middle.edit (t : Middle n X Y m j c d) (p : Packet n X Y H m j) :
    Edit n X Y m j d (addAt (eraseAt X j) c) (liftH (cutH H j (j+2*m-1)) c d) := by
  have hm := p.pos
  have hc := t.start
  have hd := t.gap
  have hn := t.stop
  refine ⟨by omega,hn,?_,lift_loop (cut_loop p (by omega)) (by omega) hn,?_,?_,?_,?_⟩
  · exact wrap_slot (trim_slot p) (p.trim_idle hc t.left)
      (p.trim_idle (by omega) t.right) (by omega)
      (fun i hi hi' => p.trim_full (by omega) (t.full i hi hi'))
  · unfold addAt eraseAt
    rw [total_add,total_sub,total_dot le_rfl (by omega),total_dot (by omega) (by omega)]
    omega
  · unfold addAt eraseAt
    rw [p.last,dot_ne (by omega),dot_ne (by omega)]
    norm_num
  · intro i hi hi'
    unfold addAt
    rw [dot_ne (by omega),add_zero]
  · have hl := p.step.prev_idle t.left
    have h₁ := p.step.after_zero (p.step.idle_val t.left).2 (t.full (c+1) (by omega) (by omega))
    unfold addAt
    rw [falls_grow (X:=eraseAt X j) (a:=c)]
    · unfold eraseAt
      rw [hl,dot_ne (by omega),sub_zero]
    · exact (p.trim_idle hc t.left).1
    · unfold eraseAt
      rw [h₁,dot_ne (by omega),sub_zero]

/-! ## A highest rise of the final matched interval

On a fully matched interval the sum of two successive heights is a
running maximum. This identifies an opening in the final interval
that can be changed to a closing, even when the joining edge is used
in the reverse direction. -/

lemma Match.sum_step (h : Match n X Y H) (t : Match n Y Z T)
    {i : ℤ} (hi : X i + Y i = 1) :
    H (i+1) + T (i+1) = max (H i + T i) (H (i+1)) := by
  have h₁ := h.ok i
  have h₂ := t.ok i
  unfold Slot at h₁ h₂
  omega

lemma Match.sum_mono (h : Match n X Y H) (t : Match n Y Z T)
    (hab : a ≤ b) (hf : ∀ i, a ≤ i → i < b → X i + Y i = 1) :
    H a + T a ≤ H b + T b := by
  apply forward_bound (fun i => H a + T a ≤ H i + T i) a b hab le_rfl
  intro i hi hi' ih
  rw [h.sum_step t (hf i hi hi')]
  exact le_max_of_le_left ih

lemma Match.sum_upper (h : Match n X Y H) (t : Match n Y Z T)
    (hab : a ≤ b) (hf : ∀ i, a ≤ i → i < b → X i + Y i = 1)
    (ha : H a + T a ≤ c) (hc : ∀ i, a < i → i ≤ b → H i ≤ c) :
    H b + T b ≤ c := by
  apply forward_bound (fun i => H i + T i ≤ c) a b hab ha
  intro i hi hi' ih
  rw [h.sum_step t (hf i hi hi')]
  exact max_le ih (hc _ (by omega) (by omega))

lemma Packet.after (p : Packet n X Y H m j) (t : Match n Y Z T) :
    T (j+2*m) ≤ max m (T j) := by
  have hm := p.pos
  have hs (i : ℤ) (hi : j ≤ i) (hi' : i < j+2*m) : X i + Y i = 1 := by
    by_cases h : i < j+m
    · rw [p.up i hi h,p.off i hi h,add_zero]
    rw [p.zero i (by omega) (by omega),p.down i (by omega) hi',zero_add]
  have h := p.step.sum_upper t (by omega) hs (c:=max m (T j))
    (by rw [p.free,zero_add]; exact le_max_right _ _) (by
      intro i hi hi'
      apply le_max_of_le_left
      by_cases ht : i ≤ j+m
      · rw [p.step.ones_height p.up i hi.le ht,p.free]
        omega
      rw [p.step.zeros_height p.zero i (by omega) (by omega),p.high]
      omega)
  rw [(p.step.idle_val p.idle).1,zero_add] at h
  exact h

lemma Tail.start (s : Tail n X Y m j b) (p : Packet n X Y H m j) :
    H b = 0 ∧ X b = 1 ∧ Block X b (b+m) 1 ∧ b+m < j+n ∧ H (b+m) = m := by
  have hm := p.pos
  have hb := s.stop
  have hg := s.gap
  have h₀ := s.idle (b-1) (by omega) (by omega)
  have h := (p.step.idle_val h₀).2
  rw [sub_add_cancel] at h
  have h₁ := p.step.after_zero h (s.full b le_rfl hb)
  have hc : Change X b := by unfold Change; rw [h₀.1,h₁]; decide
  have hu := p.width.after hm hc
  rw [h₁] at hu
  have h₂ : b+m < j+n := by
    by_contra! hh
    have := hu (j+n-1) (by omega) (by omega)
    rw [p.last] at this
    contradiction
  have he := p.step.ones_height hu (b+m) (by omega) le_rfl
  exact ⟨h,h₁,hu,h₂,by omega⟩

structure Highest (H : Word) (b a d : ℤ) : Prop where
  lo : b ≤ d
  hi : d+1 < a
  before : ∀ i, b ≤ i → i ≤ d → H i < H (d+1)
  bound : ∀ i, b ≤ i → i ≤ a → H i ≤ H (d+1)

lemma Tail.highest (s : Tail n X Y m j b) (p : Packet n X Y H m j) :
    ∃ d, Highest H b (j+n) d ∧ m ≤ H (d+1) := by
  obtain ⟨h₀,-,-,h₁,h₂⟩ := s.start p
  have hm := p.pos
  have hn : H (j+n) = 0 := (p.step.height j).trans p.free
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (Finset.Icc b (j+n)) H
    ⟨b,Finset.mem_Icc.mpr ⟨le_rfl,s.stop.le⟩⟩
  have le (i : ℤ) (hi : b ≤ i) (hi' : i ≤ j+n) : H i ≤ H z :=
    hmax _ (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  have hm' := le (b+m) (by omega) h₁.le
  obtain ⟨r,⟨hr,hr',he⟩,hmin⟩ := Int.exists_least_of_bdd
    (P:=fun i => b ≤ i ∧ i ≤ j+n ∧ H i = H z)
    ⟨b, fun _ h => h.1⟩ ⟨z,(Finset.mem_Icc.mp hz).1,(Finset.mem_Icc.mp hz).2,rfl⟩
  have hrb : r ≠ b := by rintro rfl; omega
  have hrn : r ≠ j+n := by rintro rfl; omega
  refine ⟨r-1,⟨by omega,by omega,?_,?_⟩,by rw [sub_add_cancel]; omega⟩
  · intro i hi hi'
    rw [sub_add_cancel,he]
    have hh := le i hi (by omega)
    by_contra! h
    have := hmin i ⟨hi,by omega,by omega⟩
    omega
  intro i hi hi'
  rw [sub_add_cancel,he]
  exact le i hi hi'

lemma Tail.top_bits (s : Tail n X Y m j b) (p : Packet n X Y H m j)
    (h : Highest H b (j+n) d) :
    X d = 1 ∧ X (d+1) = 0 ∧ (b < d → X (d-1) = 1) ∧ H d = H (d+1)-1 := by
  have hd := h.lo
  have hd' := h.hi
  have hl := h.before d hd le_rfl
  have hr := h.bound (d+1+1) (by omega) (by omega)
  have h₁ := p.step.ok d
  have h₂ := p.step.ok (d+1)
  unfold Slot at h₁ h₂
  refine ⟨by omega,by omega,?_,by omega⟩
  intro hh
  have he := p.step.ok (d-1)
  rw [sub_add_cancel] at he
  unfold Slot at he
  have := h.before (d-1) (by omega) (by omega)
  have := s.full (d-1) (by omega) (by omega)
  omega

lemma Tail.next_height (s : Tail n X Y m j b) (p : Packet n X Y H m j)
    (t : Match n Y Z T) (h : Highest H b (j+n) d) (hm : m ≤ H (d+1)) :
    m ≤ T j ∧ Z d = 0 := by
  have hp := p.pos
  have hg := s.gap
  have hs := s.stop
  have hd := h.lo
  have hd' := h.hi
  have hb := (s.start p).1
  have hn : H (j+n) = 0 := (p.step.height j).trans p.free
  have hu := p.step.sum_mono t hd'.le (fun i hi hi' => s.full i (by omega) hi')
  rw [hn,t.height] at hu
  have ht := t.nonneg (d+1)
  have hlow : H (d+1) ≤ T j := by omega
  have h₀ : Block Y (j+2*m) b 0 := fun i hi hi' => (s.idle i hi hi').2
  have h₁ := p.after t
  have h₂ := t.zeros_height h₀ b (by omega) le_rfl
  have h₃ := p.step.sum_upper t hs.le s.full (c:=max (H (d+1)) (T b))
    (by rw [hb,zero_add]; exact le_max_right _ _)
    (fun i hi hi' => le_max_of_le_left (h.bound i hi.le hi'))
  rw [hn,t.height] at h₃
  have hsmall : T b < H (d+1) := by omega
  have h₄ := p.step.sum_upper t hd (fun i hi hi' => s.full i hi (by omega))
    (c:=H (d+1)-1) (by omega) (fun i hi hi' => by
      have := h.before i hi.le hi'
      omega)
  obtain ⟨hx,-,-,hdh⟩ := s.top_bits p h
  have e := p.step.ok d
  have e' := t.ok d
  unfold Slot at e e'
  exact ⟨by omega,by omega⟩

/-- The second change extends a run on the left by two places and
shortens one run on the right by one place. They can be the same run. -/
lemma two_more (hc : j ≤ c) (hd : c+2 ≤ d) (hn : d < j+n)
    (h₀ : X (c-1) = 0) (h₁ : X c = 0) (h₂ : X (c+1) = 0) (h₃ : X (c+2) = 1)
    (hl : c+2 < d → X (d-1) = 1) (ht : X d = 1) (hr : X (d+1) = 0) :
    total (falls (eraseAt (addAt (addAt X (c+1)) c) d)) j n = total (falls X) j n := by
  let u := addAt X (c+1)
  let v := addAt u c
  have hu : falls u = falls X := by
    apply falls_grow
    · rwa [add_sub_cancel_right]
    · exact h₂
    · rw [show c+1+1=c+2 by omega,h₃]
  have hv : falls v = falls X := by
    rw [← hu]
    apply falls_grow
    · unfold u addAt
      rw [h₀,dot_ne (by omega),add_zero]
    · unfold u addAt
      rw [h₁,dot_ne (by omega),add_zero]
    · unfold u addAt
      rw [h₂,dot_eq rfl,zero_add]
  have he (i : ℤ) (hi : c+2 ≤ i) : v i = X i := by
    unfold v u addAt
    rw [dot_ne (show i ≠ c+1 by omega),dot_ne (show i ≠ c by omega),add_zero,add_zero]
  have hp : v (d-1) = 1 := by
    rcases hd.eq_or_lt with e | e
    · rw [← e,show c+2-1=c+1 by omega]
      unfold v u addAt
      rw [h₂,dot_eq rfl,dot_ne (by omega),add_zero,zero_add]
    rw [he _ (by omega),hl e]
  change total (falls (eraseAt v d)) j n = _
  unfold eraseAt
  rw [falls_shrink hp ((he _ hd).trans ht) ((he _ (by omega)).trans hr),
    total_sub,total_add,hv,total_dot (by omega) (by omega),total_dot (by omega) hn]
  omega

lemma Tail.edit (s : Tail n X Y m j b) (p : Packet n X Y H m j)
    (h : Highest H b (j+n) d) (hc : b = c+2) :
    Edit n X Y m j d (eraseAt (addAt (addAt (eraseAt X j) (c+1)) c) d)
      (liftH (liftH (cutH H j (j+2*m-1)) c d) (c+1) d) := by
  have hm := p.pos
  have hg := s.gap
  have hd := h.lo
  have hn := h.hi
  have hz (i : ℤ) (hi : j+2*m ≤ i) (hi' : i < b) :
      Idle (eraseAt X j) (eraseAt Y (j+2*m-1)) i :=
    p.trim_idle hi (s.idle i hi hi')
  have hu (i : ℤ) (hi : b ≤ i) : eraseAt X j i = X i := by
    unfold eraseAt
    rw [dot_ne (by omega),sub_zero]
  obtain ⟨ht,hr,hl,-⟩ := s.top_bits p h
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact raise_slot (trim_slot p) (hz c (by omega) (by omega))
      (hz (c+1) (by omega) (by omega)) ((hu d hd).trans ht) (by omega)
      (fun i hi hi' => p.trim_full (by omega) (s.full i (by omega) (by omega)))
  · apply lift_loop _ (by omega) (by omega)
    exact lift_loop (cut_loop p (by omega)) (by omega) (by omega)
  · unfold eraseAt addAt
    rw [total_sub,total_add,total_add,total_sub,total_dot le_rfl (by omega),
      total_dot (by omega) (by omega),total_dot (by omega) (by omega),total_dot (by omega) (by omega)]
    omega
  · dsimp only [eraseAt,addAt]
    rw [p.last,dot_ne (by omega),dot_ne (by omega),dot_ne (by omega),dot_ne (by omega)]
    norm_num
  · intro i hi hi'
    unfold eraseAt addAt
    rw [dot_ne (show i ≠ c+1 by omega), dot_ne (show i ≠ c by omega),
      dot_ne (show i ≠ d by omega),add_zero,add_zero,sub_zero]
  · apply two_more (by omega) (by omega) (by omega)
    · exact (hz _ (by omega) (by omega)).1
    · exact (hz _ (by omega) (by omega)).1
    · exact (hz _ (by omega) (by omega)).1
    · rw [← hc,hu _ le_rfl]
      exact (s.start p).2.1
    · intro he
      rw [hu _ (by omega),hl (by omega)]
    · rw [hu d hd,ht]
    · rw [hu _ (by omega),hr]

/-! ## Producing the joins -/

section Construction

variable [NeZero n] {F : Factor n k} {x q l : Vertex n k}

/-- The local edit gives a new orbit with either fewer runs, or a
strictly shorter run. The two orientations need different proofs
that the marked position is not a landing position. -/
lemma make_shorter (p : Packet n (bit x) (bit (F.perm x)) (F.height x) m j)
    (hw : F.WideOrbit x m) (ha : 2 ≤ countRuns x)
    (ed : Edit n (bit x) (bit (F.perm x)) m j d u v)
    (hq : F.perm.SameCycle x q) (he : EdgeAt F.perm 1 q l (F.perm x))
    (hfree : ¬ Landing (bit q) (bit (F.perm q)))
    (hd : bit l d = 0)
    (hlate : j+2*m-1 = 0 → u 1 = 1 → ∀ i, 0 < i → i < j+n → bit l i ≤ u i) :
    ∃ s, Shorter F q s m j := by
  have hm := p.pos
  have hn := p.len
  have hd₁ := ed.low
  have hd₂ := ed.high
  obtain ⟨y,hy,hfy⟩ := F.realize_on ed.loop (fun i _ _ => ed.slot i)
    (ed.weight.trans (bit_sum x j))
  have hr : countRuns x = countRuns q := F.cycle_runs hq
  have heq : countRuns y = countRuns q - falls (bit x) j := by
    rw [← hr]
    exact (falls_window (bit_per y) (bit_bin y) ed.binary hy ed.last).trans
      (ed.peaks.trans p.first_falls)
  obtain ⟨h₀,h₁,h₂⟩ := p.delta
  refine ⟨⟨y,l,F.perm x,if j+2*m-1 = 0 then 1 else 0⟩,
    hn,he,ha.trans_eq hr,hfree,ed.scar p hy hfy,
    (fun z hz => hw z (hq.trans hz)),?_,?_,?_,rfl,?_,?_,?_,?_⟩
  · change countRuns y ≤ countRuns q
    omega
  · intro h
    change countRuns y < countRuns q
    rw [h₁ h] at heq
    omega
  · intro h
    change countRuns y = countRuns q
    rw [heq,h₂ h,sub_zero]
  · intro i
    change bit l i + bit (F.perm y) i ≤ 1
    obtain ⟨a,ha,ha',he'⟩ := on_period (n:=n) j i
    rw [he' _ (bit_per l),he' _ (bit_per (F.perm y))]
    by_cases h : a = d
    · rw [h,hd,zero_add]
      exact (bit_bin _ _).2
    have hadj : bit l a + bit (F.perm x) a ≤ 1 := by
      have hu := ((F.step q).ok a).2.2.1
      rcases he with ⟨e,e'⟩ | ⟨e,e'⟩ <;> simp only [Perm.one_apply] at e e' <;>
        rw [e',e] at hu <;> omega
    rw [hfy _ ha ha']
    unfold addAt eraseAt
    rw [dot_ne h]
    unfold dot
    split <;> omega
  · exact p.down _ (by omega) (by omega)
  · intro i hi hi' h
    change bit (F.perm x) i ≤ bit (F.perm y) i
    rw [hfy _ hi hi']
    unfold addAt eraseAt
    rw [dot_ne h]
    unfold dot
    split <;> omega
  intro h h' i hi hi'
  change bit y 1 = 1 at h'
  change bit l i ≤ bit y i
  rw [hy 1 (by omega) (by omega)] at h'
  rw [hy i (by omega) hi']
  exact hlate h h' i hi hi'

lemma propose (F : Factor n k) (x : Vertex n k) (m j : ℤ)
    (p : Packet n (bit x) (bit (F.perm x)) (F.height x) m j)
    (hw : F.WideOrbit x m) :
    bit x = terminal n k j ∨ ∃ q s, F.perm.SameCycle x q ∧ Shorter F q s m j := by
  by_cases hex : ∃ i, j+2*m ≤ i ∧ i < j+n ∧ bit x i = 1
  swap
  · exact Or.inl (p.single (bit_sum x j) hex)
  right
  have hm := p.pos
  have ha := p.multiple hex
  have hs : 2*total (bit x) 0 n + 3 ≤ n := by rw [bit_sum]; have := F.slack; omega
  rcases p.cases hs hex with ⟨c,d,t⟩ | ⟨b,t⟩
  · have hlate : j+2*m-1 = 0 → addAt (eraseAt (bit x) j) c 1 = 1 →
        ∀ i, 0 < i → i < j+n → bit x i ≤ addAt (eraseAt (bit x) j) c i := by
      intro h _ i hi _
      unfold addAt eraseAt
      rw [dot_ne (show i ≠ j by omega)]
      unfold dot
      split <;> omega
    obtain ⟨s,he⟩ := make_shorter p hw ha (t.edit p) (q:=x) (l:=x)
      SameCycle.rfl (Or.inl ⟨rfl,rfl⟩) p.not_land t.right.1 hlate
    exact ⟨x,s,SameCycle.rfl,he⟩
  obtain ⟨d,hh,hd⟩ := t.highest p
  obtain ⟨hT,hZ⟩ := t.next_height p (F.step _) hh hd
  have hq : F.perm.SameCycle x (F.perm x) := sameCycle_apply_right.mpr SameCycle.rfl
  have ed := t.edit p hh (show b = b-2+2 by omega)
  have he := make_shorter p hw ha ed hq (l:=F.perm (F.perm x))
    (Or.inr ⟨rfl,rfl⟩) (p.reverse_not_land (F.step _) hT) hZ
  have hgap := t.gap
  have hlo := hh.lo
  have hlate : j+2*m-1 = 0 →
      eraseAt (addAt (addAt (eraseAt (bit x) j) (b-2+1)) (b-2)) d 1 = 1 → False := by
    intro h h'
    have hx : bit x 1 = 0 := by rw [show (1:ℤ) = j+2*m by omega]; exact p.idle.1
    dsimp only [eraseAt,addAt] at h'
    rw [hx,dot_ne (by omega),dot_ne (by omega),dot_ne (by omega),dot_ne (by omega)] at h'
    omega
  obtain ⟨s,he'⟩ := he (fun h h' => (hlate h h').elim)
  exact ⟨_,s,hq,he'⟩

end Construction

end KneserCycles

open KneserCycles

theorem OMA.solution : OMA.R_oeis_a354568_R2.H1 := by
  intro n k hk hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨F⟩ := factor_exists hk hn
  choose t ht using terminal_exists (n:=n) (k:=k) (by omega)
  apply finish F t ht (propose F)
  have hinj : Function.Injective (fun i : Fin 3 => t i.val) := by
    intro i j h
    have he := congrArg bit h
    change bit (t (i.val : ℤ)) = bit (t (j.val : ℤ)) at he
    rw [ht,ht] at he
    rcases lt_trichotomy (i.val : ℤ) (j.val : ℤ) with h₁ | h₁ | h₁
    · exact (terminal_ne hk (by omega) h₁ (by omega) he).elim
    · exact Fin.ext (by omega)
    exact (terminal_ne hk (by omega) h₁ (by omega) he.symm).elim
  simpa using Fintype.card_le_of_injective _ hinj
