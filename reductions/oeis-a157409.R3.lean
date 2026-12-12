import OMAStatements.S_oeis_a157409

-- Reduction oeis-a157409.R3
-- Credit: @teamwong111
/-!
A descent for Luschny's conjecture, OEIS A157409.
The first step concerns consecutive exceptions. The second concerns isolated
ones, restricted to lifts of smaller powers whose first pair is late.
The lifts of all eleven positive exceptional seeds are dealt with unconditionally
by a stable block of fourteen trits and a finite modular computation.
-/
namespace OMA.R_oeis_a157409_R3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a157409.R1.lean#L15-L35 (via LTS Wiki)
lemma adjacent (x : ℕ) :
    (∃ k : ℕ, 0<k ∧ 2*x/3^k%6=3) ↔ ∃ j : ℕ, x/3^j%9=5 := by
  have half (j : ℕ) : 2*x/3^j/2=x/3^j := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm (3^j) 2,← Nat.div_div_eq_div_mul]
    simp
  constructor
  · rintro ⟨k,pk,eq⟩
    induction k with
    | zero => omega
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul] at eq
      by_cases prev : 2*x/3^j%6=3
      · apply ih _ prev
        by_contra! zero
        have : j=0 := by omega
        simp [this] at prev
        omega
      · exact ⟨j,by rw [←half]; omega⟩
  · rintro ⟨j,h⟩
    rw [←half] at h
    exact ⟨j+1,by omega,by rw [pow_succ,←Nat.div_div_eq_div_mul]; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a157409.R1.lean#L266-L281 (via LTS Wiki)
private lemma small_exact {n : ℕ} (lim : n≤26) :
    (¬∃ k : ℕ,0<k ∧ 2^n/3^k%6=3) ↔ n∈({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) := by
  have check : ∀ n : Fin 27, (∀ k : Fin 27,0<k.val → 2^n.val/3^k.val%6≠3) ↔
      n.val∈({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) := by decide +kernel
  have finite := check ⟨n,by omega⟩
  constructor
  · intro h
    exact finite.mp (fun k pos eq => h ⟨k,pos,eq⟩)
  · intro h ⟨k,pos,eq⟩
    by_cases small : k<27
    · exact (finite.mpr h) ⟨k,small⟩ pos eq
    · have bound := Nat.pow_le_pow_right (by decide : 0<2) lim
      have grow := Nat.pow_le_pow_right (by decide : 0<3) (show 27≤k by omega)
      have gap : 2^26<3^27 := by decide
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt bound (lt_of_lt_of_le gap grow))] at eq
      contradiction

/-- Repeated cubing with bounded residues, to certify the finite initial segment. -/
lemma cubes (k : ℕ) :
    4^(3^k) ≡ Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^3 % 3^59) k [MOD 3^59] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ (3:ℕ) k, pow_mul]
    exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm

/-- A residue through position j+1 determines the pair at j. -/
lemma same_pair {x y t j : ℕ} (h : x ≡ y [MOD 3^t]) (hj : j+2 ≤ t) :
    x / 3^j % 9 = y / 3^j % 9 := by
  have d : 3^j * 9 ∣ 3^t := by
    rw [show (9 : ℕ) = 3^2 by decide, ← pow_add]
    exact pow_dvd_pow _ hj
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, show x % (3^j * 9) = y % (3^j * 9) from h.of_dvd d]

/-- Cubing a congruence modulo M raises its precision to 3M if 3 divides M. -/
lemma cube_lift {x y M : ℕ} (d : 3 ∣ M) (h : x ≡ y [MOD M]) :
    x^3 ≡ y^3 [MOD 3*M] := by
  have t : 3 ∣ x^2 + x*y + y^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have e := h.of_dvd d
    refine ((e.pow 2).add (e.mul_right y) |>.add_right (y^2)).trans ?_
    rw [show y^2+y*y+y^2 = 3*y^2 by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := t
  have eq : x^3 + y*(x^2+x*y+y^2) = y^3 + x*(x^2+x*y+y^2) := by ring
  rw [hv] at eq
  apply Nat.ModEq.add_right_cancel' (y*(3*v))
  rw [eq]
  apply Nat.ModEq.add_left
  simpa only [mul_left_comm, mul_comm, mul_assoc] using (h.mul_left' 3).mul_right v

/-- The first fourteen trits above the unchanged block are stable. -/
lemma stable {k : ℕ} (hk : 15 ≤ k) :
    4^(3^k) ≡ 1 + 3^(k+1)*987001 [MOD 3^(k+1+14)] := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := (cubes 15).of_dvd (show 3^(15+1+14) ∣ 3^59 from pow_dvd_pow _ (by decide))
    exact h.trans (by decide +kernel)
  | succ k hk ih =>
    have h := cube_lift (by exact dvd_pow_self _ (by omega)) ih
    rw [pow_succ (3:ℕ) k, pow_mul, show k+1+1+14 = (k+1+14)+1 by omega, pow_succ' (3:ℕ) (k+1+14)]
    refine h.trans ?_
    have d : 3 * 3^(k+1+14) ∣ 3^(k+1)*3^(k+1) := by
      rw [← pow_succ', ← pow_add]
      exact pow_dvd_pow _ (by omega)
    rw [show (1 + 3^(k+1)*987001)^3 =
        1 + 3^(k+1+1)*987001 + (3^(k+1)*3^(k+1))*(3*987001^2 + 3^(k+1)*987001^3) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left d _)

/- Check the finite table of lifts using repeated cubing, without building the full powers. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma early {a k : ℕ} (ha : a ≤ 25)
    (hk : k < 15) (large : 25 < a+2*3^k) :
    ∃ j : ℕ, 2^(a+2*3^k) / 3^j % 9 = 5 := by
  have table : ∀ b : Fin 26,
      ∀ i : Fin 15, 25 < b.val+2*3^i.val →
      ∃ j : Fin 58, (2^b.val * Nat.rec (motive := fun _ => ℕ) 4
        (fun _ x => x^3 % 3^59) i.val) / 3^j.val % 9 = 5 := by decide +kernel
  obtain ⟨j,hj⟩ := table ⟨a,by omega⟩ ⟨k,hk⟩ large
  refine ⟨j.val, ?_⟩
  rw [pow_add, pow_mul, show (2:ℕ)^2 = 4 by decide]
  exact (same_pair ((cubes k).mul_left (2^a)) (by omega : j.val+2 ≤ 59)).trans hj

/-- Every positive listed exception shifted by twice a power of three has a witness
    as soon as the shifted exponent exceeds 26. -/
theorem seed_lift {a k : ℕ} (ha : a ≤ 25)
    (seed : a+1 ∈ ({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ))
    (large : 25 < a+2*3^k) :
    ∃ j : ℕ, 2^(a+2*3^k) / 3^j % 9 = 5 := by
  by_cases hk : k < 15
  · exact early ha hk large
  have table : ∀ b : Fin 26, b.val+1 ∈ ({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) →
      ∃ j : Fin 13, (2^b.val * 987001) / 3^j.val % 9 = 5 := by decide +kernel
  obtain ⟨j,hj⟩ := table ⟨a,by omega⟩ seed
  have small : 2^a < 3^(k+1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha)
      (lt_of_lt_of_le (by decide : 2^25 < 3^16) (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨k+1+j.val, ?_⟩
  rw [pow_add 2, pow_mul 2, show (2:ℕ)^2 = 4 by decide]
  have h := (stable (k := k) (by omega)).mul_left (2^a)
  rw [same_pair h (by omega : k+1+j.val+2 ≤ k+1+14), pow_add (3:ℕ) (k+1) j.val,
      ← Nat.div_div_eq_div_mul, mul_add, mul_one, mul_left_comm (2^a),
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt small, zero_add]
  exact hj

/-- The three forbidden pairs characterize a simultaneous miss at x and 2*x.
In their absence, every digit 2 is isolated from all nonzero neighbors. -/
lemma isolated_twos (x : ℕ) :
    (∀ j : ℕ, x / 3^j % 9 ≠ 5 ∧ x / 3^j % 9 ≠ 7 ∧ x / 3^j % 9 ≠ 8) ↔
    (∀ j : ℕ, x / 3^j % 9 ≠ 5) ∧ (∀ j : ℕ, 2*x / 3^j % 9 ≠ 5) := by
  have half (j : ℕ) : 2*x / 3^j / 2 = x / 3^j := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (3^j) 2, ← Nat.div_div_eq_div_mul]
    simp
  constructor
  · intro h
    refine ⟨fun j => (h j).1, ?_⟩
    rintro (_ | j) bad
    · rw [pow_zero, Nat.div_one] at bad
      have h0 := h 0
      rw [pow_zero, Nat.div_one] at h0
      omega
    · rw [pow_succ, ← Nat.div_div_eq_div_mul] at bad
      have hj := h j
      rw [← half] at hj
      have hj1 := h (j+1)
      rw [← half, pow_succ, ← Nat.div_div_eq_div_mul] at hj1
      have cases : 2*x / 3^j / 3 % 18 = 5 ∨ 2*x / 3^j / 3 % 18 = 14 := by omega
      rcases cases with h5 | h14
      · have h6 : 2*x / 3^j / 3 % 6 = 5 := by omega
        omega
      · omega
  · rintro ⟨hx, hy⟩
    have aux (u : ℕ) (h : ∀ j : ℕ, u / 3^j % 9 ≠ 5 ∧ u / 3^j / 2 % 9 ≠ 5) :
        u % 6 ≠ 5 := by
      induction u using Nat.strong_induction_on with
      | h u ih =>
        intro bad
        have base := h 0
        rw [pow_zero, Nat.div_one] at base
        have next : u / 3 % 6 ≠ 5 := by
          apply ih (u/3) (by omega)
          intro j
          simpa only [pow_succ', Nat.div_div_eq_div_mul] using h (j+1)
        omega
    intro j
    have next : 2*x / 3^j / 3 % 6 ≠ 5 := by
      apply aux
      intro i
      have a := hx (j+1+i)
      rw [← half] at a
      have b := hy (j+1+i)
      simpa only [pow_add, pow_one, Nat.div_div_eq_div_mul] using And.intro b a
    have hyj := hy j
    have hj := hx j
    rw [← half] at hj ⊢
    omega

/-- Look for any one of the three pairs 12, 21, 22.
Equivalently, rule out two consecutive exceptional exponents above the cutoff. -/
def H1 : Prop := ∀ m : ℕ, 25 < m →
    ∃ j : ℕ, 2^m / 3^j % 9 = 5 ∨ 2^m / 3^j % 9 = 7 ∨ 2^m / 3^j % 9 = 8

/-- Transfer a delayed pair in a smaller power to the upper part of its lift.
The two extra digit tests single out a possible isolated exception. -/
def H2 : Prop := ∀ a k : ℕ, 25 < a → a < 4*3^k →
    (∀ i : ℕ, i < k → 2^a / 3^i % 9 ≠ 5) →
    (∃ j : ℕ, 2^a / 3^k / 3^j % 9 = 5) →
    let x := 2^(a+2*3^k)
    (∃ i : ℕ, x / 3^i % 18 = 10 ∨ x / 3^i % 18 = 11) →
    (∃ i : ℕ, x / 3^i % 9 = 7 ∨ x / 3^i % 9 = 8) →
    ∃ j : ℕ, x / 3^k / 3^j % 9 = 5

/-- The two tests in the transfer step are automatic for an isolated miss. -/
lemma neighbor_tests (m : ℕ) (miss : ∀ j : ℕ, 2^m / 3^j % 9 ≠ 5)
    (left : ∃ j : ℕ, 2^(m-1) / 3^j % 9 = 5)
    (right : ∃ j : ℕ, 2^(m+1) / 3^j % 9 = 5) (pos : 0 < m) :
    (∃ i : ℕ, 2^m / 3^i % 18 = 10 ∨ 2^m / 3^i % 18 = 11) ∧
    (∃ i : ℕ, 2^m / 3^i % 9 = 7 ∨ 2^m / 3^i % 9 = 8) := by
  constructor
  · obtain ⟨j,h⟩ := left
    refine ⟨j, ?_⟩
    have hdiv : 2^m / 3^j / 2 = 2^(m-1) / 3^j := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm (3^j), ← Nat.div_div_eq_div_mul]
      congr 1
      conv => lhs; arg 1; rw [← Nat.sub_add_cancel pos, pow_succ]
      simp
    rw [← hdiv] at h
    omega
  · by_contra no
    obtain ⟨j,h⟩ := right
    rw [pow_succ'] at h
    exact ((isolated_twos (2^m)).mp (fun i =>
      ⟨miss i, fun a => no ⟨i, Or.inl a⟩, fun a => no ⟨i, Or.inr a⟩⟩)).2 j h

/-- Low pairs survive the lift without restriction on a. -/
lemma inherited (a k i : ℕ) (hi : i < k) :
    2^(a+2*3^k) / 3^i % 9 = 2^a / 3^i % 9 := by
  have h : 4^(3^k) ≡ 1 [MOD 3^(k+1)] := by
    clear hi
    induction k with
    | zero => decide
    | succ k ih =>
      have h := cube_lift (by exact dvd_pow_self _ (by omega)) ih
      rw [pow_succ (3:ℕ) k, pow_mul, pow_succ' (3:ℕ) (k+1)]
      simpa only [one_pow] using h
  rw [pow_add, pow_mul, show (2:ℕ)^2 = 4 by decide]
  apply same_pair (t := k+1) _ (by omega)
  simpa only [mul_one] using h.mul_left (2^a)

/-- All lifts from the entire initial range, including the nonexceptional seeds. -/
lemma initial_lift {a k : ℕ} (ha : a ≤ 25) (large : 25 < a+2*3^k) :
    ∃ j : ℕ, 2^(a+2*3^k) / 3^j % 9 = 5 := by
  by_cases hk : k < 15
  · exact early ha hk large
  by_cases seed : a+1 ∈ ({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ)
  · exact seed_lift ha seed large
  have table : ∀ b : Fin 26, b.val+1 ∉ ({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) →
      ∃ j : Fin 15, 2^b.val / 3^j.val % 9 = 5 := by decide +kernel
  obtain ⟨j,hj⟩ := table ⟨a,by omega⟩ seed
  exact ⟨j.val, (inherited a k j.val (by omega)).trans hj⟩

lemma descent (h1 : H1) (h2 : H2) (m : ℕ) (hm : 25 < m) :
    ∃ j : ℕ, 2^m / 3^j % 9 = 5 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let k := Nat.log 3 (m/2)
    have lower : 3^k ≤ m/2 := Nat.pow_log_le_self 3 (by omega)
    have upper : m/2 < 3^k*3 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    let a := m-2*3^k
    have size : a < 4*3^k := by unfold a; omega
    have pos : 0 < 3^k := Nat.pow_pos (by decide)
    have smaller : a < m := by unfold a; omega
    have eq : a+2*3^k = m := by unfold a; omega
    by_cases small : a ≤ 25
    · rw [← eq]
      exact initial_lift small (by omega)
    by_contra miss
    have bad : ∀ j : ℕ, 2^m / 3^j % 9 ≠ 5 := fun j h => miss ⟨j,h⟩
    have low (i : ℕ) (hi : i < k) : 2^a / 3^i % 9 ≠ 5 := by
      rw [← inherited a k i hi, eq]
      exact bad i
    obtain ⟨j,hj⟩ := ih a smaller (by omega)
    have ge : k ≤ j := Nat.le_of_not_gt (fun h => low j h hj)
    have delayed : ∃ t : ℕ, 2^a / 3^k / 3^t % 9 = 5 := by
      refine ⟨j-k, ?_⟩
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le ge, hj]
    have right : ∃ t : ℕ, 2^(m+1) / 3^t % 9 = 5 := by
      by_contra none
      have both := (isolated_twos (2^m)).mpr ⟨bad, fun i h =>
        none ⟨i, by rw [pow_succ']; exact h⟩⟩
      obtain ⟨i,hit⟩ := h1 m hm
      rcases hit with b | b | b
      · exact (both i).1 b
      · exact (both i).2.1 b
      · exact (both i).2.2 b
    obtain ⟨l,r⟩ := neighbor_tests m bad (ih (m-1) (by omega) (by omega)) right (by omega)
    have step := h2 a k (by omega) size low delayed
    dsimp only at step
    rw [eq] at step
    obtain ⟨t,ht⟩ := step l r
    exact bad (k+t) (by rw [pow_add, ← Nat.div_div_eq_div_mul]; exact ht)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157409.main := by
  intro h1 h2
  ext n
  change (¬ ∃ k : ℕ, 0 < k ∧ 2^n / 3^k % 6 = 3) ↔ _
  by_cases small : n ≤ 26
  · exact small_exact small
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have w := (adjacent (2^m)).mpr (descent h1 h2 m (by omega))
  rw [← pow_succ'] at w
  constructor
  · intro no
    exact (no w).elim
  · intro mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    omega

end OMA.R_oeis_a157409_R3
