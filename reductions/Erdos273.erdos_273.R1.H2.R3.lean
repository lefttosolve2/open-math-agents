import OMAReductions.R_Erdos273_erdos_273_R1

/-!
# Two independent remainder classes for Erdős 273

Credit: @ihor-sokoliuk
The parity argument and combine_halves below come from
https://github.com/lefttosolve2/open-math-agents/pull/140695.
See also the three fixed palettes in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos273.erdos_273.R1.H2.R2.lean.

A construction which repeatedly splits one progression into d children and
spends d-1 distinct fresh labels on all but one child must begin by spending
2, then 3 and 6, then 9 and 18. Here a label for a child divides its period.
Indeed at current period q ≤ 6 a divisor of q*d above 12 has complement ≤ d/2,
so d-1 ≤ 13 + (d/2 rounded down) + 1 and d ≤ 30. The three forced choices
follow by checking those arities. Two such constructions cannot be disjoint.

Assign 1 mod 2 and 4 mod 6. Cover the two remaining classes 0,2 mod 6
by any two disjoint options from the singleton 3 and the families in the
first two hypotheses, after translating one option by 2. This can leave
3 free for the opposite half.

For the first family split 0 mod 6 into three children. Two singleton
groups and a binary splitting group each handle a progression modulo 18.
A fourth group handles it via fifths, with any five of six packets. A packet
covers one child modulo 90 by a single label, three labels, or seven labels.
One whole group, and one packet even when using the fourth group, are free
for the opposite half. In particular that half can use either 9 or 18,
whereas all three previous fixed palettes used both.

For the second family split 0 mod 6 into five children. Use 5,15,30 on
the first three. On the remaining two use independent covers of periods
600 and 2520. This avoids both 9 and 18. In particular, taking the three
groups 9,18 and the binary group in the first family gives two disjoint
covers of 0 mod 6. Adding the common labels 2,3,6 then gives two complete
half-covers sharing only three labels, improving eight in PR #140695.
These two covers can instead be combined into one omitting 3.

We give a sufficient
condition, with no necessity claim for the reserved prefix.
-/

namespace OMA.R_Erdos273_erdos_273_R1_H2_R3

/-- Two disjoint sets of half-moduli give a cover of both parity classes. -/
private theorem combine_halves :
    let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
    ∀ s t : Finset ℕ, C s → C t → Disjoint s t → OMA.R_Erdos273_erdos_273_R1.H2 := by
  classical
  intro C s t hs ht disj
  obtain ⟨ps,a,hsa⟩ := hs
  obtain ⟨pt,b,htb⟩ := ht
  let P := (s ∪ t).image (fun d : ℕ => 2*d+1)
  let R (p : ℕ) := if (p-1)/2 ∈ s then 2*a ((p-1)/2) else 2*b ((p-1)/2)+1
  refine ⟨P,R,?_,?_,?_⟩
  · obtain ⟨d,hd,_⟩ := hsa 0
    exact ⟨_,Finset.mem_image.mpr ⟨d,Finset.mem_union_left _ hd,rfl⟩⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    have bound : 2 ≤ d ∧ (2*d+1).Prime := (Finset.mem_union.mp hd).elim (ps d) (pt d)
    exact ⟨bound.2,by omega⟩
  · intro n _
    by_cases e : n%2=0
    · obtain ⟨d,hd,matchd⟩ := hsa (n/2)
      refine ⟨2*d+1,Finset.mem_image.mpr ⟨d,Finset.mem_union_left _ hd,rfl⟩,?_⟩
      have half : 2*d/2=d := by omega
      simp only [R,half,if_pos hd,Nat.add_sub_cancel]
      exact (show 2*(n/2) = n by omega) ▸ matchd.mul_left' 2
    · obtain ⟨d,hd,matchd⟩ := htb (n/2)
      have ds := fun x : d ∈ s => Finset.disjoint_left.mp disj x hd
      refine ⟨2*d+1,Finset.mem_image.mpr ⟨d,Finset.mem_union_right _ hd,rfl⟩,?_⟩
      have half : 2*d/2=d := by omega
      simp only [R,half,if_neg ds,Nat.add_sub_cancel]
      exact (show 2*(n/2)+1 = n by omega) ▸ (matchd.mul_left' 2).add_right 1

/-- Each group covers a single progression, before translation. -/
def H1 : Prop :=
  let packet : Fin 6 → Finset ℕ :=
    ![{5}, {15}, {30}, {90}, {54,135,270}, {14,21,63,35,105,210,315}]
  let groups (i : Fin 6) : Fin 4 → Finset ℕ :=
    ![{9}, {18}, {36,8,48,96,288}, (Finset.univ.erase i).biUnion packet]
  ∀ i j, (∀ d ∈ groups i j, 5 ≤ d ∧ d ≠ 6 ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ groups i j, 18*n ≡ a d [MOD d]

/-- A second cover of the multiples of six, avoiding both 9 and 18. -/
def H2 : Prop :=
  let B : Finset ℕ := {5,14,15,20,21,30,35,50,56,63,75,90,105,120,140,168,200,210,300,315,600}
  (∀ d ∈ B, 5 ≤ d ∧ d ≠ 6 ∧ (2*d+1).Prime) ∧
    ∃ b : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ B, 6*n ≡ b d [MOD d]

/-- One half-cover leaving two disjoint options for the two remaining
progressions of the opposite half. No upper bound on its labels or period. -/
def H3 : Prop :=
  let packet : Fin 6 → Finset ℕ :=
    ![{5}, {15}, {30}, {90}, {54,135,270}, {14,21,63,35,105,210,315}]
  let groups (i : Fin 6) : Fin 4 → Finset ℕ :=
    ![{9}, {18}, {36,8,48,96,288}, (Finset.univ.erase i).biUnion packet]
  let B : Finset ℕ := {5,14,15,20,21,30,35,50,56,63,75,90,105,120,140,168,200,210,300,315,600}
  ∃ (s : Finset ℕ) (a : ℕ → ℕ) (i : Fin 6) (e : Fin 3 ↪ Fin 4),
    let A := Finset.univ.biUnion (fun k => groups i (e k))
    let options : Fin 3 → Finset ℕ := ![{3}, A, B]
    (∀ d ∈ s, 3 ≤ d ∧ d ≠ 6 ∧ (2*d+1).Prime) ∧
    (∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]) ∧
    ∃ x y, Disjoint (options x) (options y) ∧
      Disjoint s (options x) ∧ Disjoint s (options y)

theorem main : H1 → H2 → H3 → OMA.R_Erdos273_erdos_273_R1.H2 := by
  classical
  intro h₁ h₂ h₃
  let packet : Fin 6 → Finset ℕ :=
    ![{5}, {15}, {30}, {90}, {54,135,270}, {14,21,63,35,105,210,315}]
  let groups (i : Fin 6) : Fin 4 → Finset ℕ :=
    ![{9}, {18}, {36,8,48,96,288}, (Finset.univ.erase i).biUnion packet]
  let B : Finset ℕ := {5,14,15,20,21,30,35,50,56,63,75,90,105,120,140,168,200,210,300,315,600}
  obtain ⟨s,a,i,e,good,cov,x,y,hxy,hxs,hys⟩ := h₃
  let G (k : Fin 3) := groups i (e k)
  have sep : ∀ x y : Fin 3, x ≠ y → Disjoint (G x) (G y) := by
    have h : ∀ t : Fin 6, ∀ x y : Fin 4, x ≠ y →
        Disjoint (groups t x) (groups t y) := by
      unfold groups packet
      decide
    exact fun x y hxy => h i (e x) (e y) (e.injective.ne hxy)
  have localCover : ∀ k : Fin 3, ∃ b : ℕ → ℕ,
      ∀ n : ℕ, ∃ d ∈ G k, 18*n ≡ b d [MOD d] := fun k => (h₁ i (e k)).2
  choose b hb using localCover
  let U := Finset.univ.biUnion G
  have owner : ∀ d ∈ U, ∃ k, d ∈ G k := by
    intro d hd
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hd
    exact ⟨k,hk⟩
  choose! slot hslot using owner
  let c (d : ℕ) := b (slot d) d + 6*(slot d).val
  have child (k : Fin 3) (m : ℕ) : ∃ d ∈ U, 18*m + 6*k.val ≡ c d [MOD d] := by
    obtain ⟨d,hd,hmod⟩ := hb k m
    have hU : d ∈ U := Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hd⟩
    have he : slot d = k := by
      by_contra h
      exact Finset.disjoint_left.mp (sep _ _ h) (hslot d hU) hd
    refine ⟨d,hU,?_⟩
    simpa only [c,he] using hmod.add_right (6*k.val)
  let options : Fin 3 → Finset ℕ := ![{3}, U, B]
  have valid (j : Fin 3) : (∀ d ∈ options j, 3 ≤ d ∧ d ≠ 6 ∧ (2*d+1).Prime) ∧
      ∃ f : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ options j, 6*n ≡ f d [MOD d] := by
    fin_cases j
    · refine ⟨(show ∀ d ∈ ({3} : Finset ℕ), 3 ≤ d ∧ d ≠ 6 ∧ (2*d+1).Prime by decide),
        fun _ => 0, ?_⟩
      exact fun n => ⟨3,Finset.mem_singleton_self 3,by change 6*n % 3 = 0 % 3; omega⟩
    · refine ⟨fun d hd => ?_, c, ?_⟩
      · have h := (h₁ i (e (slot d))).1 d (hslot d hd)
        exact ⟨by omega,h.2⟩
      · intro n
        let k : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
        have he : 18*(n/3) + 6*k.val = 6*n := by dsimp [k]; omega
        exact he ▸ child k (n/3)
    · refine ⟨fun d hd => ?_,h₂.2⟩
      have h := h₂.1 d hd
      exact ⟨by omega,h.2⟩
  obtain ⟨px,f,hf⟩ := valid x
  obtain ⟨py,g,hg⟩ := valid y
  let t : Finset ℕ := {2,6} ∪ (options x ∪ options y)
  let r (d : ℕ) := if d = 2 then 1 else if d = 6 then 4
    else if d ∈ options x then f d else g d + 2
  refine combine_halves s t ⟨fun d hd => ⟨by have := (good d hd).1; omega,
    (good d hd).2.2⟩,a,cov⟩ ⟨?_,r,?_⟩ ?_
  · intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact (show ∀ z ∈ ({2,6} : Finset ℕ), 2 ≤ z ∧ (2*z+1).Prime by decide) d h
    · have hp := (Finset.mem_union.mp h).elim (px d) (py d)
      exact ⟨by omega,hp.2.2⟩
  · intro n
    by_cases h2 : n % 2 = 1
    · refine ⟨2,Finset.mem_union_left _ (by decide),?_⟩
      simpa [Nat.ModEq,r] using h2
    by_cases h6 : n % 6 = 4
    · refine ⟨6,Finset.mem_union_left _ (by decide),?_⟩
      simpa [Nat.ModEq,r] using h6
    by_cases h0 : n % 6 = 0
    · obtain ⟨d,hd,hm⟩ := hf (n/6)
      have p := px d hd
      refine ⟨d, Finset.mem_union_right _ (Finset.mem_union_left _ hd),?_⟩
      rw [show 6*(n/6) = n by omega] at hm
      simpa only [r,if_neg (show d ≠ 2 by omega),if_neg p.2.1,if_pos hd] using hm
    · obtain ⟨d,hd,hm⟩ := hg (n/6)
      have p := py d hd
      have hn : d ∉ options x := fun h => Finset.disjoint_left.mp hxy h hd
      refine ⟨d, Finset.mem_union_right _ (Finset.mem_union_right _ hd),?_⟩
      have h := hm.add_right 2
      rw [show 6*(n/6)+2 = n by omega] at h
      simpa only [r,if_neg (show d ≠ 2 by omega),if_neg p.2.1,if_neg hn] using h
  · refine Finset.disjoint_left.mpr ?_
    intro d hd hdt
    rcases Finset.mem_union.mp hdt with h | h
    · have hgood := good d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      omega
    · exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hxs hd)
        (Finset.disjoint_left.mp hys hd)

end OMA.R_Erdos273_erdos_273_R1_H2_R3
