import OMAStatements.S_oeis_a351832

-- Credit: @MacChan1203
-- A351832: sixth-power descent, a certified finite range, and a
-- two-variable congruence criterion with an unrestricted square factor.
namespace OMA.R_oeis_a351832_R3

-- Adapted from @Ethant35, retaining the original credits to @Cameron-Lyons.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b2c94433ee22a5e4bc8c0b4dacca1d0ff0c03de/reductions/oeis-a351832.R2.lean#L8-L121 (via LTS Wiki)
-- In the credited R1 lemmas below the private predicate Rep is expanded.
-- The case split now returns just the eleven previously solved classes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L12-L21 (via LTS Wiki)
private theorem of_signed (n : ℕ) (x y z m : ℤ)
    (h : (n : ℤ) + z^2 + m^2 = x^6 + y^6) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  have hn : n + z.natAbs^2 + m.natAbs^2 = x.natAbs^6 + y.natAbs^6 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, (by decide : Even 2).pow_abs,
      (by decide : Even 6).pow_abs] using h
  rcases le_total z.natAbs m.natAbs with hzm | hmz
  · exact ⟨m.natAbs, x.natAbs, y.natAbs, z.natAbs, hzm, hn⟩
  · exact ⟨z.natAbs, x.natAbs, y.natAbs, m.natAbs, hmz, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L24-L28 (via LTS Wiki)
private theorem shift4 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 4) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := -(((n:ℤ)-u^6+20)/8)
  have h : (n:ℤ) = u^6-8*t-20 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+2*t-2) (t^3-2*t-4)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L30-L34 (via LTS Wiki)
private theorem shift7 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 7) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := ((n:ℤ)-u^6+89)/8
  have h : (n:ℤ) = u^6+8*t-89 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+4*t-5) (t^3-2*t-8)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L36-L40 (via LTS Wiki)
private theorem shift0 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%256 = 0) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := -(((n:ℤ)-u^6+1280)/256)
  have h : (n:ℤ) = u^6-256*t-1280 := by dsimp [t]; omega
  apply of_signed n t u (4*t^2+8*t-16) (t^3-8*t-32)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L42-L50 (via LTS Wiki)
private theorem one_mod_eight (n : ℕ) (hn : n%8 = 1) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let roots : List ℕ := [1, 5, 57, 35, 49, 11, 23, 51, 31, 27, 25, 61, 17, 43, 55, 45, 63, 59, 7, 29, 15, 53, 41, 13, 33, 37, 39, 3, 47, 21, 9, 19]
  have tab : ∀ i : Fin 32, (roots.getD i.val 0)^6%256 = 8*i.val+1 := by decide
  let i : Fin 32 := ⟨n%256/8, by omega⟩
  let u := roots.getD i.val 0
  have hk : n%256 = 8*i.val+1 := by dsimp [i]; omega
  have hu : u^6%256 = n%256 := (tab i).trans hk.symm
  have hu' : (u:ℤ)^6%256 = (n:ℤ)%256 := by exact_mod_cast hu
  exact shift0 n (u:ℤ) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L52-L56 (via LTS Wiki)
private theorem fourteen_mod_sixteen (n : ℕ) (hn : n%16 = 14) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := ((n:ℤ)+178)/16
  have h : (n:ℤ) = 16*t-178 := by dsimp [t]; omega
  apply of_signed n t t (t^3-2*t^2-6*t-3) (t^3+2*t^2+2*t-13)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L68-L86 (via LTS Wiki)
lemma other_residues (n : ℕ) (hx : n%8 ≠ 2) (hy : n%8 ≠ 3) (hz : n%16 ≠ 6) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  by_cases h : n%8 = 1
  · exact one_mod_eight n h
  by_cases h4 : n%8 = 4
  · exact shift4 n 0 (by norm_num; omega)
  by_cases h5 : n%8 = 5
  · exact shift4 n 1 (by norm_num; omega)
  by_cases h7 : n%8 = 7
  · exact shift7 n 0 (by norm_num; omega)
  by_cases h0 : n%8 = 0
  · exact shift7 n 1 (by norm_num; omega)
  exact fourteen_mod_sixteen n (by omega)


/-- Symmetric bases t+h and t-h. Write the two squares as the sum and
difference of t^3 + b*t - a*c and a*t^2 + c*t + e. Matching the fourth
and second coefficients leaves a linear polynomial in t. -/
lemma symmetric_family (n : ℕ) (h a b c e t : ℤ)
    (hb : 2*b = 15*h^2 - a^2) (he : 2*a*e = 15*h^4 - b^2 - c^2)
    (hn : (n:ℤ) = 4*c*(a*b-e)*t + 2*(h^6-a^2*c^2-e^2)) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  apply of_signed n (t+h) (t-h) ((t^3 + b*t-a*c) - (a*t^2+c*t+e))
    ((t^3 + b*t-a*c) + (a*t^2+c*t+e))
  rw [hn]
  linear_combination 2*t^4 * hb + 2*t^2 * he

-- The instance with step 1608 was also found by @perturbedmuffin.
lemma more_classes (n : ℕ) (hh : n%952 = 934 ∨
    n%1544 = 1158 ∨
    n%1608 = 702 ∨
    n%2856 = 2646 ∨
    n%2952 = 2430 ∨
    n%4824 = 1206) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  rcases hh with h | h | h | h | h | h
  · let t := (((n:ℤ)+1922)/952)
    apply symmetric_family n 2 4 22 2 (-31) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+37442)/1544)
    apply symmetric_family n 2 2 28 2 (-137) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+2514)/1608)
    apply symmetric_family n 2 6 12 6 5 t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := -(((n:ℤ)+3490242)/2856)
    apply symmetric_family n 2 12 (-42) 102 (-497) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+3474)/2952)
    apply symmetric_family n 2 4 22 6 (-35) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+42210)/4824)
    apply symmetric_family n 2 2 28 6 (-145) t (by norm_num) (by norm_num)
    norm_num [t]
    omega

/-- A square root of -1 modulo r gives a norm of size exactly r.
Using floor(sqrt(r-1)) keeps the upper bound strict even at squares. -/
theorem norm_of_root (r w : ℕ) (hr : 0 < r) (hw : r ∣ w^2+1) :
    ∃ a b : ℤ, a^2+b^2 = (r : ℤ) := by
  let s := Nat.sqrt (r-1)
  have hs : s*s < r := by
    have h : s*s ≤ r-1 := Nat.sqrt_le _
    omega
  have ht : r ≤ (s+1)*(s+1) := by
    have h : r-1 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    omega
  rcases ht.eq_or_lt with heq | hlt
  · refine ⟨((s+1:ℕ):ℤ), 0, ?_⟩
    rw [heq, Nat.cast_mul, pow_two, zero_pow (by decide : 2 ≠ 0), add_zero]
  let f : Fin (s+1) × Fin (s+1) → Fin r := fun p =>
    ⟨(p.1.val + w*p.2.val) % r, Nat.mod_lt _ hr⟩
  obtain ⟨p,q,hpq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hlt)
  let a : ℤ := p.1.val - (q.1.val : ℤ)
  let b : ℤ := p.2.val - (q.2.val : ℤ)
  have hem : (p.1.val + w*p.2.val) % r = (q.1.val + w*q.2.val) % r :=
    congrArg Fin.val he
  have hez : ((p.1.val:ℤ) + (w:ℤ)*p.2.val) % r =
      ((q.1.val:ℤ) + (w:ℤ)*q.2.val) % r := by exact_mod_cast hem
  have hd : (r:ℤ) ∣ a+w*b := by
    convert Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hez) using 1
    dsimp [a,b]
    ring
  have hwr : (r:ℤ) ∣ (w:ℤ)^2+1 := by exact_mod_cast hw
  have dvd : (r:ℤ) ∣ a^2+b^2 := by
    rw [show a^2+b^2 = (a+w*b)*(a-w*b) + ((w:ℤ)^2+1)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hwr _)
  have pos : 0 < a^2+b^2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hpq
        dsimp [a] at ha
        dsimp [b] at hb
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  have bound (i j : Fin (s+1)) : ((i.val:ℤ) - j.val)^2 < (r:ℤ) := by
    have hss : (s:ℤ)*s < (r:ℤ) := by exact_mod_cast hs
    have h1 : 0 ≤ (s:ℤ) + ((i.val:ℤ) - j.val) := by omega
    have h2 : 0 ≤ (s:ℤ) - ((i.val:ℤ) - j.val) := by omega
    nlinarith only [hss, mul_nonneg h1 h2]
  have ha : a^2 < (r:ℤ) := bound p.1 q.1
  have hb : b^2 < (r:ℤ) := bound p.2 q.2
  have lo := Int.le_of_dvd pos dvd
  refine ⟨a,b,?_⟩
  by_contra hne
  have hp : 0 < a^2+b^2-(r:ℤ) := by omega
  have high := Int.le_of_dvd hp (dvd_sub dvd (dvd_refl _))
  omega

theorem of_cofactor (n : ℕ)
    (h : ∃ x y k r w : ℕ, 0 < r ∧ n + k^2*r = x^6 + y^6 ∧ r ∣ w^2+1) :
    ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6 := by
  obtain ⟨x,y,k,r,w,hr,eq,hw⟩ := h
  obtain ⟨a,b,hab⟩ := norm_of_root r w hr hw
  apply of_signed n x y (k*a) (k*b)
  calc
    _ = (n:ℤ) + (k:ℤ)^2 * (a^2+b^2) := by ring
    _ = _ := by rw [hab]; exact_mod_cast eq

/-- Multiplying the bases by d and the two square roots by d^3
preserves the defining equation and the order of the square roots. -/
theorem scale (n d : ℕ)
    (h : ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) :
    ∃ m x y z : ℕ, z ≤ m ∧ d^6*n + z^2 + m^2 = x^6 + y^6 := by
  obtain ⟨m,x,y,z,hzm,eq⟩ := h
  refine ⟨d^3*m,d*x,d*y,d^3*z,Nat.mul_le_mul_left _ hzm,?_⟩
  calc
    _ = d^6 * (n+z^2+m^2) := by ring
    _ = _ := by rw [eq]; ring

/-- Use small bases on every exceptional class up to 2^16 - 1. -/
def H1 : Prop := ∀ n : ℕ, n < 65536 → (n%8 = 2 ∨ n%8 = 3 ∨ n%16 = 6) →
    ∃ m x y z : ℕ, x ≤ 25 ∧ y ≤ 25 ∧ z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6

/-- Odd sixth-power-free inputs. Both bases and the square factor are free.
The remaining cofactor only has to divide a value of W^2+1. -/
def H2 : Prop := ∀ n : ℕ, 65536 ≤ n → n%8 = 3 →
    (∀ d : ℕ, 1 < d → ¬ d^6 ∣ n) →
    ∃ x y k r w : ℕ, 0 < r ∧ n + k^2*r = x^6 + y^6 ∧ r ∣ w^2+1

/-- Even sixth-power-free inputs, excluding the R2 progressions. -/
def H3 : Prop := ∀ n : ℕ, 65536 ≤ n → (n%8 = 2 ∨ n%16 = 6) →
    (∀ d : ℕ, 1 < d → ¬ d^6 ∣ n) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
       n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    ∃ x y k r w : ℕ, 0 < r ∧ n + k^2*r = x^6 + y^6 ∧ r ∣ w^2+1

theorem bounded (small : H1) (n : ℕ) (hn : n < 65536) :
    ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6 := by
  by_cases hr : n%8 = 2 ∨ n%8 = 3 ∨ n%16 = 6
  · obtain ⟨m,x,y,z,_,_,hzm,eq⟩ := small n hn hr
    exact ⟨m,x,y,z,hzm,eq⟩
  · exact other_residues n (fun h => hr (.inl h))
      (fun h => hr (.inr (.inl h))) (fun h => hr (.inr (.inr h)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351832.main := by
  intro small oddCase evenCase n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases short : n < 65536
    · exact bounded small n short
    have big : 65536 ≤ n := Nat.le_of_not_lt short
    by_cases fac : ∃ d : ℕ, 1 < d ∧ d^6 ∣ n
    · obtain ⟨d,hd,a,ha⟩ := fac
      have hp : 0 < d^6*a := by rw [← ha]; omega
      have hl : a < n := by
        rw [ha]
        exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hp)
          (Nat.one_lt_pow (by decide) hd)
      rw [ha]
      exact scale a d (ih a hl)
    have free : ∀ d : ℕ, 1 < d → ¬ d^6 ∣ n := fun d hd dv => fac ⟨d,hd,dv⟩
    by_cases odd : n%8 = 3
    · exact of_cofactor n (oddCase n big odd free)
    by_cases evenHard : n%8 = 2 ∨ n%16 = 6
    · by_cases more : n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
          n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206
      · exact more_classes n more
      · exact of_cofactor n (evenCase n big evenHard free more)
    exact other_residues n (fun h => evenHard (.inl h)) odd (fun h => evenHard (.inr h))

end OMA.R_oeis_a351832_R3
