import OMAStatements.S_oeis_a188039

namespace OMA.S_oeis_a188039
open Real
noncomputable abbrev r2 := sqrt 2

/-! ### sqrt 2 -/

lemma rq : r2*r2=2 := mul_self_sqrt (by norm_num)

lemma rp : 0 < r2 := by positivity

lemma r1 : 1 < r2 := by nlinarith [rq,rp]

lemma rl : r2 < 3 / 2 := by nlinarith [rq,rp]

lemma un : (3+2*r2)*(3 - 2*r2)=1 := by nlinarith [rq]

lemma f2 : ⌊2*r2⌋=2 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith [r1,rl]

/-! ### The zeros of A188038 -/

lemma s1 : s 1=1 := by
  unfold s
  have h1 : ⌊((1 : ℕ) : ℝ)*r2⌋=1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [r1,rl]
  have h2 : ⌊((1 : ℕ) : ℝ)*r2 - 2*r2⌋=-2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [r1,rl]
  rw [h1,h2,f2]
  norm_num

lemma s2 (m : ℕ) :
    s (m+2)=0 ↔ Int.fract ((m : ℝ)*r2) < 3 - 2*r2 := by
  unfold s
  have hf0 := Int.fract_nonneg ((m : ℝ)*r2)
  have hf1 := Int.fract_lt_one ((m : ℝ)*r2)
  have e1 : ((m+2 : ℕ) : ℝ)*r2 - 2*r2=(m : ℝ)*r2 := by
    push_cast
    ring
  have e2 : ((m+2 : ℕ) : ℝ)*r2=(⌊(m : ℝ)*r2⌋ : ℝ) +
      (Int.fract ((m : ℝ)*r2)+2*r2) := by
    rw [← add_assoc,Int.floor_add_fract]
    push_cast
    ring
  rw [e1,e2,Int.floor_intCast_add,f2]
  rcases lt_or_ge (Int.fract ((m : ℝ)*r2)) (3 - 2*r2) with h | h
  · have h2 : ⌊Int.fract ((m : ℝ)*r2)+2*r2⌋=2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith [r1]
    rw [h2]
    exact ⟨fun _ => h,fun _ => by ring⟩
  · have h3 : ⌊Int.fract ((m : ℝ)*r2)+2*r2⌋=3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith [rl]
    rw [h3]
    exact ⟨fun h' => by omega,fun h' => absurd h' (not_lt.mpr h)⟩

/-! ### The set {m : frac(m sqrt 2) < 3 - 2 sqrt 2} -/

/-- g(k)=3k+2 floor(k sqrt 2); the zeros of A188038 are the g(k)+2. -/
noncomputable def g (k : ℕ) : ℕ := 3*k+2*⌊(k : ℝ)*r2⌋₊

lemma fg (k : ℕ) : Int.fract ((g k : ℝ)*r2) < 3 - 2*r2 := by
  have hp0 : (⌊(k : ℝ)*r2⌋₊ : ℝ) ≤ k*r2 := Nat.floor_le (by positivity)
  have hp1 : (k : ℝ)*r2 < ⌊(k : ℝ)*r2⌋₊+1 := Nat.lt_floor_add_one _
  have hε : 0 < 3 - 2*r2 := by linarith [rl]
  have hfr : Int.fract ((g k : ℝ)*r2) =
      (3 - 2*r2)*((k : ℝ)*r2 - ⌊(k : ℝ)*r2⌋₊) := by
    rw [Int.fract_eq_iff]
    refine ⟨mul_nonneg hε.le (by linarith),?_,4*k+3*⌊(k : ℝ)*r2⌋₊,?_⟩
    · nlinarith [r1]
    · unfold g
      push_cast
      linear_combination (2*(k : ℝ))*rq
  rw [hfr]
  exact mul_lt_of_lt_one_right hε (by linarith)

lemma eg (m : ℕ) (h : Int.fract ((m : ℝ)*r2) < 3 - 2*r2) :
    ∃ k,g k=m := by
  have hγ0 := Int.fract_nonneg ((m : ℝ)*r2)
  have hdef : (m : ℝ)*r2 =
      (⌊(m : ℝ)*r2⌋ : ℝ)+Int.fract ((m : ℝ)*r2) :=
    (Int.floor_add_fract _).symm
  have hq0 : (⌊(m : ℝ)*r2⌋ : ℝ) ≤ m*r2 := Int.floor_le _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- (3m - 2q) r - (3q - 4m)=(3+2r) frac(m r),which lies in [0,1)
  have key : (3*(m : ℝ) - 2*⌊(m : ℝ)*r2⌋)*r2 -
      (3*⌊(m : ℝ)*r2⌋ - 4*(m : ℝ)) =
      (3+2*r2)*Int.fract ((m : ℝ)*r2) := by
    rw [show Int.fract ((m : ℝ)*r2) =
      (m : ℝ)*r2 - ⌊(m : ℝ)*r2⌋ by linarith]
    linear_combination (-2*(m : ℝ))*rq
  have hlt : (3+2*r2)*Int.fract ((m : ℝ)*r2) < 1 := by
    have := mul_lt_mul_of_pos_left h (by linarith [rp] : (0 : ℝ) < 3+2*r2)
    linarith [un]
  have hge : 0 ≤ (3+2*r2)*Int.fract ((m : ℝ)*r2) :=
    mul_nonneg (by linarith [rp]) hγ0
  have hK : 0 ≤ 3*(m : ℤ) - 2*⌊(m : ℝ)*r2⌋ := by
    have : (2*⌊(m : ℝ)*r2⌋ : ℝ) ≤ 3*m := by nlinarith [rl]
    have h' : 2*⌊(m : ℝ)*r2⌋ ≤ 3*(m : ℤ) := by exact_mod_cast this
    omega
  have hP : 0 ≤ 3*⌊(m : ℝ)*r2⌋ - 4*(m : ℤ) := by
    have hKr : (0 : ℝ) ≤ (3*(m : ℝ) - 2*⌊(m : ℝ)*r2⌋)*r2 := by
      have : (0 : ℝ) ≤ 3*(m : ℝ) - 2*⌊(m : ℝ)*r2⌋ := by exact_mod_cast hK
      exact mul_nonneg this rp.le
    have : (-1 : ℝ) < 3*⌊(m : ℝ)*r2⌋ - 4*(m : ℝ) := by linarith
    have h' : (-1 : ℤ) < 3*⌊(m : ℝ)*r2⌋ - 4*(m : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hK
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le hP
  have hk' : (k : ℝ)=3*(m : ℝ) - 2*⌊(m : ℝ)*r2⌋ := by
    have : ((k : ℤ) : ℝ)=((3*(m : ℤ) - 2*⌊(m : ℝ)*r2⌋ : ℤ) : ℝ) := by rw [hk]
    push_cast at this
    exact this
  have hp' : (p : ℝ)=3*⌊(m : ℝ)*r2⌋ - 4*(m : ℝ) := by
    have : ((p : ℤ) : ℝ)=((3*⌊(m : ℝ)*r2⌋ - 4*(m : ℤ) : ℤ) : ℝ) := by rw [hp]
    push_cast at this
    exact this
  have hfl : ⌊(k : ℝ)*r2⌋₊=p := by
    rw [Nat.floor_eq_iff (by positivity),hk',hp']
    constructor <;> linarith
  refine ⟨k,?_⟩
  unfold g
  rw [hfl]
  omega

lemma gM : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold g
  have : ⌊(k : ℝ)*r2⌋₊ ≤ ⌊((k+1 : ℕ) : ℝ)*r2⌋₊ :=
    Nat.floor_le_floor (by push_cast; nlinarith [rp])
  omega

lemma zI (n : ℕ) : (1 ≤ n ∧ s n=0) ↔ ∃ k,g k+2=n := by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := by
      rcases n with _ | _ | m
      · omega
      · rw [s1] at h2
        norm_num at h2
      · exact ⟨m,rfl⟩
    obtain ⟨k,hk⟩ := eg m ((s2 m).mp h2)
    exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨by omega,(s2 (g k)).mpr (fg k)⟩

theorem n0 (n : ℕ) : Nat.nth (fun n => 1 ≤ n ∧ s n=0) n=g n+2 := by
  have hmono : StrictMono (fun k => g k+2) := fun i j hij => by
    have := gM hij
    show g i+2 < g j+2
    omega
  have hinf : (Set.ofPred (fun n => 1 ≤ n ∧ s n=0)).Infinite :=
    Set.infinite_of_injective_forall_mem hmono.injective
      (fun k => show 1 ≤ g k+2 ∧ s (g k+2)=0 from (zI _).mpr ⟨k,rfl⟩)
  have h := Nat.nth_comp_of_strictMono (p := fun n => 1 ≤ n ∧ s n=0) (n := n) hmono
    (fun k hk => by
      obtain ⟨j,hj⟩ := (zI k).mp hk
      exact ⟨j,hj⟩)
    (fun hfi => absurd hfi hinf)
  have htrue : (fun i => 1 ≤ g i+2 ∧ s (g i+2)=0)=fun _ => True := by
    funext i
    exact propext ⟨fun _ => trivial,fun _ => (zI _).mpr ⟨i,rfl⟩⟩
  simp only [htrue,Nat.nth_true] at h
  exact h.symm

theorem cj : ∀ n : ℕ,1 ≤ n → a (1+n)=f n := by
  intro n _
  unfold a f
  rw [show 1+n - 1=n by omega,n0]
  unfold g
  ring

end OMA.S_oeis_a188039

theorem OMA.solution : type_of% @OMA.S_oeis_a188039.main :=
  OMA.S_oeis_a188039.cj
