import OMAStatements.S_oeis_a210380

namespace OMA.R_oeis_a210380_R1


open OMA.S_oeis_a210380

/-- The minimum in the definition of the OEIS sequence is attained. -/
theorem attained (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ a n) ∧ SquareSumFree S := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ S : Finset ℕ, S.card = n ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ m) ∧ SquareSumFree S})
  refine ⟨4 * n + 1, (Finset.range n).image (fun i => 4 * i + 1), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega), Finset.card_range]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range] at hi
    omega
  · intro x hx y hy _ hsq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz⟩ := hsq
    have hm := congrArg (fun t : ℕ => t % 4) hz
    have hr : z % 4 < 4 := Nat.mod_lt _ (by decide)
    have hz4 : z*z % 4 = 0 ∨ z*z % 4 = 1 := by
      rw [Nat.mul_mod]; interval_cases h : z % 4 <;> decide
    change (4*i+1+(4*j+1)) % 4 = (z*z)%4 at hm
    omega

/-- An exact bound on large complete blocks already gives the OEIS uniform error. -/
theorem fromAligned (q₀ : ℕ)
    (bound : ∀ q ≥ q₀, ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ 32*q) →
      SquareSumFree S → S.card ≤ 11*q) :
    ∃ k : ℝ, ∀ n : ℕ, 1 ≤ n → (32/11 : ℝ)*n - k ≤ a n := by
  refine ⟨(32*q₀ + 31 : ℕ), ?_⟩
  intro n _
  obtain ⟨S, hc, hr, hf⟩ := attained n
  let q := q₀ + (a n + 31)/32
  have hq : q ≥ q₀ := by dsimp [q]; omega
  have hlo : a n ≤ 32*q := by dsimp [q]; omega
  have hhi : 32*q ≤ a n + (32*q₀+31) := by dsimp [q]; omega
  have hn := bound q hq S (fun x hx => ⟨(hr x hx).1, (hr x hx).2.trans hlo⟩) hf
  rw [hc] at hn
  have h : 32*n ≤ 11*(a n + (32*q₀+31)) := by omega
  exact_mod_cast (show (32/11 : ℝ)*(n : ℝ) - ((32*q₀+31 : ℕ) : ℝ) ≤ (a n : ℝ) by
    have ht : (32 : ℝ)*n ≤ 11*((a n : ℝ) + ((32*q₀+31 : ℕ) : ℝ)) := by exact_mod_cast h
    linarith)



open scoped Classical

/-- Stability far from the two patterns, in the distinct-summand convention.
Herdade (2015), Chapter 2, Sections 2.5–2.6, gives the shifting argument. -/
def H1 : Prop := ∀ d : ℕ, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (32*q) →
  SquareSumFree S → 11*q < S.card → ∃ b : Bool,
  let M := (Finset.Icc 1 (32*q)).filter fun x =>
    let r := x%32
    r % 4 == 1 || r == 14 || r == 30 || r == (if b then 10 else 26)
  d*(S \ M).card < 32*q

/-- Seventh-power indicator form of the quadratic averaging inequality
with p=7/4, q=7/3 (Han, Kovač, Lacey, Madrid and Yang, Theorem 1.6). -/
def H2 : Prop := ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∀ U V : Finset ℕ, U ⊆ Finset.Icc 1 N →
  V ⊆ Finset.Icc 1 N → N * (∑ x ∈ U, (V.filter (fun y => IsSquare (x+y))).card)^7 ≤ C*(N.sqrt/256)^7*U.card^4*V.card^4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210380.main := by
  classical
  let chosen (b : Bool) (r : ℕ) : Bool :=
    r % 4 == 1 || r == 14 || r == 30 || r == (if b then 10 else 26)

  have residueWitness (b : Bool) (r : Fin 32) (h : chosen b r = false) :
      ∃ s : Fin 32, chosen b (((s : ℕ)^2 + 32 - (r : ℕ)) % 32) = true := by
    revert h r b
    decide


  have missingNeighbors (b : Bool) (N x T : ℕ) (hx : x ≤ N)
      (large : 128*(T+2) ≤ N.sqrt) (outside : chosen b (x % 32) = false) :
      ∃ f : Fin T → ℕ, Function.Injective f ∧
        ∀ i, 1 ≤ f i ∧ f i ≤ N ∧ chosen b (f i % 32) = true ∧ IsSquare (x + f i) := by
    obtain ⟨s, hs⟩ := residueWitness b ⟨x % 32, Nat.mod_lt _ (by decide)⟩ outside
    let root (i : Fin T) := 32 * (x.sqrt / 32 + 1 + (i : ℕ)) + (s : ℕ)
    have limits (i : Fin T) : x.sqrt < root i ∧ root i ≤ x.sqrt + 32*(T+2) := by
      dsimp [root]
      have := s.isLt
      have := i.isLt
      omega
    have sqBounds (i : Fin T) : x < (root i)^2 ∧ (root i)^2 ≤ x + N := by
      obtain ⟨hl, hu⟩ := limits i
      constructor
      · exact (Nat.lt_succ_sqrt' x).trans_le (Nat.pow_le_pow_left hl 2)
      · have h := Nat.pow_le_pow_left hu 2
        let D := 32*(T+2)
        have hd : 4*D ≤ N.sqrt := by dsimp [D]; omega
        have hsx := Nat.sqrt_le_sqrt hx
        have h1 := Nat.mul_le_mul_right D hsx
        have h2 := Nat.mul_le_mul_left N.sqrt hd
        have h3 := Nat.mul_le_mul_right D hd
        have h4 := Nat.sqrt_le' N
        have h5 := Nat.sqrt_le' x
        change root i ^ 2 ≤ (x.sqrt+D)^2 at h
        nlinarith
    refine ⟨fun i => (root i)^2-x, ?_, ?_⟩
    · intro i j hij
      have hi := (sqBounds i).1
      have hj := (sqBounds j).1
      change (root i)^2-x = (root j)^2-x at hij
      have he : (root i)^2 = (root j)^2 := by omega
      have hr : root i = root j := by nlinarith [sq_nonneg ((root i : ℤ)-(root j : ℤ))]
      apply Fin.ext
      dsimp [root] at hr
      omega
    · intro i
      dsimp only
      obtain ⟨hl,hu⟩ := sqBounds i
      have hadd : x + ((root i)^2-x) = (root i)^2 := by omega
      refine ⟨by omega, by omega, ?_, root i, by simpa [pow_two] using hadd⟩
      have hmod : (root i)^2 % 32 = (s : ℕ)^2 % 32 := by
        simp [root, pow_two, Nat.mul_mod, Nat.add_mod]
      have same : ((root i)^2 - x) % 32 = ((s : ℕ)^2+32-x%32)%32 := by omega
      simpa only [same] using hs


  let pattern (b : Bool) (N : ℕ) : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun x => chosen b (x%32))

  have cardPattern (b : Bool) (q : ℕ) : (pattern b (32*q)).card ≤ 11*q := by
    let R := (Finset.range 32).filter (fun r => chosen b r)
    have hr : R.card = 11 := by cases b <;> decide
    have hinj : (pattern b (32*q)).card ≤ ((Finset.range q) ×ˢ R).card := by
      apply Finset.card_le_card_of_injOn (fun x => ((x-1)/32,x%32))
      · intro x hx
        obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1,hx2⟩ := Finset.mem_Icc.mp hi
        apply Finset.mem_product.mpr
        dsimp only
        exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩⟩
      · intro x hx y hy he
        have xp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
        have yp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        dsimp only at h₁ h₂
        omega
    simpa [Finset.card_product,hr,Nat.mul_comm] using hinj

  let edges (U V : Finset ℕ) : ℕ :=
    ∑ x ∈ U, (V.filter (fun y => IsSquare (x+y))).card
  intro stab improve
  obtain ⟨C,N₀,hI⟩ := improve
  obtain ⟨q₀,hS⟩ := stab C
  apply fromAligned (q₀ + N₀ + 65536)
  intro q hq S hin hf
  by_contra! hbig
  let N := 32*q
  have hN : 512 ≤ N.sqrt := Nat.le_sqrt.mpr (by dsimp [N]; omega)
  let T := N.sqrt / 256
  have ht : 0 < T := by dsimp [T]; omega
  have hbound : 128*(T+2) ≤ N.sqrt := by dsimp [T]; omega
  have hsub : S ⊆ Finset.Icc 1 N := fun x hx => Finset.mem_Icc.mpr (hin x hx)
  obtain ⟨b,hb⟩ := hS q (by omega) S hsub hf hbig
  let M := pattern b N
  let U := S \ M
  let V := M \ S
  have huv : V.card < U.card :=
    Finset.card_sdiff_lt_card_sdiff_iff.mpr ((cardPattern b q).trans_lt hbig)
  have usub : U ⊆ Finset.Icc 1 N := fun _ hx => hsub (Finset.mem_sdiff.mp hx).1
  have vsub : V ⊆ Finset.Icc 1 N := fun _ hy => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
  have degree (x : ℕ) (hx : x ∈ U) : T ≤ (V.filter (fun y => IsSquare (x+y))).card := by
    have hxm := (Finset.mem_sdiff.mp hx).2
    have hxi := usub hx
    have hout : chosen b (x%32) = false := by
      by_contra! ho
      exact hxm (Finset.mem_filter.mpr ⟨hxi,by simpa using ho⟩)
    obtain ⟨f,fi,hf'⟩ := missingNeighbors b N x T (Finset.mem_Icc.mp hxi).2 hbound hout
    have him : (Finset.univ : Finset (Fin T)).card ≤ (V.filter (fun y => IsSquare (x+y))).card := by
      apply Finset.card_le_card_of_injOn f _ fi.injOn
      intro i _
      obtain ⟨lo,hi,hm,hsq⟩ := hf' i
      have mem : f i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,hm⟩
      have ne : x ≠ f i := fun he => hxm (he ▸ mem)
      have absent : f i ∉ S := fun hp => hf x (Finset.mem_sdiff.mp hx).1 (f i) hp ne hsq
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,absent⟩,hsq⟩
    simpa using him
  have lower : T*U.card ≤ edges U V := by
    simpa [edges,Nat.mul_comm] using Finset.sum_le_sum degree
  have upper := hI N (by dsimp [N]; omega) U V usub vsub
  change N*(edges U V)^7 ≤ C*T^7*U.card^4*V.card^4 at upper
  have hcalc : N*(T*U.card)^7 ≤ (C*U.card)*(T*U.card)^7 := calc
    N*(T*U.card)^7 ≤ N*(edges U V)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 7)
    _ ≤ C*T^7*U.card^4*V.card^4 := upper
    _ ≤ C*T^7*U.card^4*U.card^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv.le 4)
    _ = (C*U.card)*(T*U.card)^7 := by ring
  have hu : 0 < U.card := by omega
  have hfinal := Nat.le_of_mul_le_mul_right hcalc (pow_pos (Nat.mul_pos ht hu) 7)
  exact (Nat.not_lt_of_ge hfinal) hb

end OMA.R_oeis_a210380_R1
