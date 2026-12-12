import OMAStatements.S_oeis_a114726
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Analysis.SpecificLimits.Normed

namespace Conjectures.Brockhaus
noncomputable section

export OMA.S_oeis_a114726 (tab b fixedPts a)

def band (n : ℕ) : ℤ := ⌊Real.log (n:ℝ)⌋
def q0 (j : ℕ) : ℕ := ⌈Real.exp (j:ℝ)⌉₊

@[simp] theorem q1 : q0 0=1 := by simp [q0]
theorem q2 (j : ℕ) : 0 < q0 j := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem q3 (j : ℕ) : Real.exp ((j+1:ℕ):ℝ)=Real.exp (j:ℝ)*Real.exp 1 := by
  rw [Nat.cast_add,Nat.cast_one,Real.exp_add]

theorem q4 (j : ℕ) : 1 ≤ Real.exp (j:ℝ) := Real.one_le_exp (Nat.cast_nonneg _)

theorem q5 (j : ℕ) : q0 j < q0 (j+1) := by
  apply Nat.lt_ceil.mpr
  have lo:=Nat.ceil_lt_add_one (Real.exp_pos (j:ℝ)).le
  have he:=Real.exp_one_gt_two
  rw [q3]
  change (⌈Real.exp (j:ℝ)⌉₊ : ℝ) < _
  nlinarith [mul_pos (Real.exp_pos (j:ℝ)) (sub_pos.mpr he),q4 j]

theorem q6 (j : ℕ) : 2*q0 j-2 < q0 (j+1) := by
  apply Nat.lt_ceil.mpr
  rw [q3,Nat.cast_sub (by have:=q2 j;omega),Nat.cast_mul,Nat.cast_ofNat]
  have lo:=Nat.ceil_lt_add_one (Real.exp_pos (j:ℝ)).le
  unfold q0
  nlinarith [mul_pos (Real.exp_pos (j:ℝ)) (sub_pos.mpr Real.exp_one_gt_two)]

theorem q7 {j n : ℕ} (lo : q0 j ≤ n) (hi : n < q0 (j+1)) : band n=(j:ℤ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (q2 j) lo)
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_natCast]
  constructor
  · exact (Real.le_log_iff_exp_le hn).mpr (Nat.ceil_le.mp lo)
  · apply (Real.log_lt_iff_lt_exp hn).mpr
    simpa using Nat.lt_ceil.mp hi

def point : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*q0 (j+1)-point j-1

theorem q8 (j : ℕ) : q0 j ≤ point j ∧ point j < q0 (j+1) := by
  induction j with
  | zero => exact ⟨by simp [point],by simpa [point] using q5 0⟩
  | succ j ih =>
    have hp:=lt_of_lt_of_le (q2 j) ih.1
    have hb:=q6 (j+1)
    change _ ≤ 2*q0 (j+1)-point j-1 ∧ 2*q0 (j+1)-point j-1 < _
    omega

theorem q9 (j : ℕ) : 0 < point j := lt_of_lt_of_le (q2 _) (q8 _).1
theorem qa (j : ℕ) : point (j+1)+point j+1=2*q0 (j+1) := by
  have :=(q8 j).2
  change 2*q0 (j+1)-point j-1+point j+1=_
  omega
theorem qb : StrictMono point :=
  strictMono_nat_of_lt_succ fun j => (q8 j).2.trans_le (q8 (j+1)).1

def gap (j : ℕ) := q0 (j+1)-point j-1
theorem qc (j : ℕ) : point j+gap j+1=q0 (j+1) := by
  have:=(q8 j).2; unfold gap; omega
theorem qd (j : ℕ) : point j+2*gap j+1=point (j+1) := by
  have:=qa j; have:=qc j; omega

end
end Conjectures.Brockhaus

namespace Conjectures.Brockhaus
noncomputable section

def Used (n m : ℕ) : Prop := m∈tab (n-1)
def candidates (n : ℕ) : Set ℕ := {m | 0 < m ∧ ¬Used n m ∧ band m≠band (b n)}

@[simp] theorem tab_length (n : ℕ) : (tab n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

theorem qe {n : ℕ} (hn : 0 < n) : tab n=tab (n-1)++[sInf (candidates n)] := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rfl

theorem qf {n : ℕ} (hn : 0 < n) : b (n+1)=sInf (candidates n) := by
  change (tab n).getD n 0=_
  rw [qe hn,List.getD_append_right]
  · simp [show n-(n-1+1)=0 by omega,List.getD]
  · simp; omega

theorem qg {n : ℕ} (hn : 0 < n) (m : ℕ) : Used (n+1) m ↔ Used n m ∨ m=b (n+1) := by
  change m∈tab n ↔ _
  rw [qe hn,qf hn]
  simp [Used]

theorem qh {n v : ℕ} (hn : 0 < n) (hv : v∈candidates n)
    (hl : ∀ m∈candidates n,v ≤ m) : b (n+1)=v := by
  rw [qf hn]
  exact IsLeast.csInf_eq ⟨hv,hl⟩

def qi (f : ℕ) := b f=f ∧ ∀ m, Used f m ↔ 0 < m ∧ m ≤ f

def Stage (j t : ℕ) : Prop :=
  b (point j+2*t)=point j+t ∧ ∀ m, Used (point j+2*t) m ↔
    (0 < m ∧ m ≤ point j+t) ∨ (q0 (j+1) ≤ m ∧ m < q0 (j+1)+t)

theorem qj {j : ℕ} (hc : qi (point j)) : Stage j 0 := by
  refine ⟨by simpa using hc.1,fun m => ?_⟩
  simpa only [Nat.mul_zero,Nat.add_zero] using ((hc.2 m).trans (by omega))

theorem qk {j t : ℕ} (ht : t ≤ gap j) : band (point j+t)=j := by
  apply q7
  · have:=(q8 j).1;omega
  · have:=qc j; omega

theorem ql {j t : ℕ} (ht : t ≤ gap j) : band (q0 (j+1)+t)=(j+1:ℕ) := by
  apply q7
  · omega
  · have hg:=qc j
    have hq:=qd j
    have hb:=(q8 (j+1)).2
    omega

theorem qm {j t : ℕ} (ht : t ≤ gap j) (hs : Stage j t) :
    b (point j+2*t+1)=q0 (j+1)+t := by
  have hg:=qc j
  have hp:=q9 j
  have hb:=q2 (j+1)
  have hdiff : band (q0 (j+1)+t)≠band (b (point j+2*t)) := by
    rw [hs.1,ql ht,qk ht]; push_cast; omega
  apply qh (by omega)
  · exact ⟨by omega,fun h => by have:=(hs.2 _).mp h; omega,hdiff⟩
  · rintro m ⟨hm,hu,hd⟩
    by_contra! hlt
    have hfree:=mt (hs.2 m).mpr hu
    have hlo : point j+t < m := by omega
    have hhi : m < q0 (j+1) := by omega
    have hmBand:=q7 (j:=j) (n:=m) (by have:=(q8 j).1;omega) hhi
    exact hd (by rw [hs.1,qk ht,hmBand])

theorem qn {j t : ℕ} (ht : t ≤ gap j) (hs : Stage j t) (m : ℕ) :
    Used (point j+2*t+1) m ↔ (0 < m ∧ m ≤ point j+t) ∨
      (q0 (j+1) ≤ m ∧ m < q0 (j+1)+t+1) := by
  rw [qg (by have:=q9 j;omega),hs.2,qm ht hs]
  omega

theorem qo {j t : ℕ} (ht : t < gap j) (hs : Stage j t) : Stage j (t+1) := by
  have hp:=q9 j
  have hg:=qc j
  have hh:=qm ht.le hs
  have he : point j+2*(t+1)=point j+2*t+1+1 := by omega
  have low : b (point j+2*t+1+1)=point j+(t+1) := by
    apply qh (by omega)
    · refine ⟨by omega,fun h => ?_,?_⟩
      · have:=(qn ht.le hs _).mp h;omega
      · rw [hh,ql ht.le,qk (show t+1 ≤ gap j by omega)];push_cast;omega
    · rintro m ⟨hm,hu,_⟩
      have hz:=mt (qn ht.le hs m).mpr hu
      omega
  refine ⟨he ▸ low,?_⟩
  intro m
  rw [he,qg (by omega),qn ht.le hs,low]
  omega

theorem qp {j : ℕ} (hc : qi (point j)) (t : ℕ) (ht : t ≤ gap j) : Stage j t := by
  induction t with
  | zero => exact qj hc
  | succ t ih => exact qo (by omega) (ih (by omega))

theorem qq {j : ℕ} (hc : qi (point j)) : qi (point (j+1)) := by
  have hs:=qp hc (gap j) le_rfl
  have hg:=qc j
  have he:=qd j
  have hh:=qm le_rfl hs
  refine ⟨by rw [← he];omega,?_⟩
  intro m
  rw [← he,qn le_rfl hs]
  omega

theorem qr (j : ℕ) : qi (point j) := by
  induction j with
  | zero => change b 1=1 ∧ ∀ m, m∈[1] ↔ 0 < m ∧ m ≤ 1
            exact ⟨rfl,fun m => by simp;omega⟩
  | succ j ih => exact qq ih

end
end Conjectures.Brockhaus

namespace Conjectures.Brockhaus
noncomputable section

theorem qs {j n : ℕ} (lo : point j < n) (hi : n < point (j+1)) : b n≠n := by
  intro h
  let t:=(n-point j)/2
  have he:=qd j
  have hg:=qc j
  have ht : t ≤ gap j := by dsimp [t];omega
  have hs:=qp (qr j) t ht
  have cases' : n=point j+2*t ∨ n=point j+2*t+1 := by dsimp [t];omega
  rcases cases' with heven|hodd
  · rw [heven,hs.1] at h;omega
  · rw [hodd,qm ht hs] at h;omega

theorem qt (j n : ℕ) (hn : n∈fixedPts) (hb : n ≤ point j) : n∈Set.range point := by
  obtain ⟨hp,hf⟩:=hn
  induction j with
  | zero =>
    change n ≤ 1 at hb
    exact ⟨0,by change 1=n; omega⟩
  | succ j ih =>
    by_cases h : n ≤ point j
    · exact ih h
    · by_cases e : n=point (j+1)
      · exact ⟨_,e.symm⟩
      · exact (qs (j:=j) (by omega) (by omega) hf).elim

theorem qu : fixedPts=Set.range point := by
  ext n
  constructor
  · intro hn
    exact qt n n hn (qb.id_le n)
  · rintro ⟨j,rfl⟩
    exact ⟨q9 j,(qr j).1⟩

theorem qv : fixedPts.Infinite := by
  rw [qu]
  exact Set.infinite_range_of_injective qb.injective

theorem qw (j : ℕ) : a (j+1)=point j := by
  have inside (n : ℕ) : point n∈fixedPts := qu ▸ Set.mem_range_self n
  have h:=Nat.nth_comp_of_strictMono (p:=fun n => n∈fixedPts) (n:=j) qb
    (fun n hn => qu ▸ hn) (fun hf => (qv hf).elim)
  have total : (fun i => point i∈fixedPts)=(fun _ : ℕ => True) :=
    funext (fun i => propext ⟨fun _ => trivial,fun _ => inside i⟩)
  rw [total,Nat.nth_true] at h
  exact h.symm

end
end Conjectures.Brockhaus

namespace Conjectures.Brockhaus
open Filter
open scoped Topology
noncomputable section

def qx : ℝ := 2*Real.exp 1/(Real.exp 1+1)

theorem qy : 0 < qx := by unfold qx; positivity
theorem qz : qx*(Real.exp 1+1)=2*Real.exp 1 :=
  div_mul_cancel₀ _ (by positivity)

theorem qA (j : ℕ) :
    qx*Real.exp ((j+1:ℕ):ℝ)+qx*Real.exp (j:ℝ)=2*Real.exp ((j+1:ℕ):ℝ) := by
  rw [q3]
  linear_combination Real.exp (j:ℝ)*qz

theorem qB (j : ℕ) : |(point j:ℝ)-qx*Real.exp (j:ℝ)|≤j+1 := by
  induction j with
  | zero =>
    simp only [point,Nat.cast_one,Nat.cast_zero,Real.exp_zero,mul_one,zero_add,abs_le]
    have hp:=qy
    have ht : qx < 2 := by
      unfold qx
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    constructor <;> linarith
  | succ j ih =>
    have he : (point (j+1):ℝ)+(point j:ℝ)+1=2*(q0 (j+1):ℝ) := by
      exact_mod_cast qa j
    have hlo : Real.exp ((j+1:ℕ):ℝ) ≤ (q0 (j+1):ℝ) := Nat.le_ceil _
    have hhi : (q0 (j+1):ℝ) < Real.exp ((j+1:ℕ):ℝ)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have ha:=qA j
    rw [abs_le] at ih ⊢
    push_cast at *
    constructor <;> linarith

theorem qC (j : ℕ) : Real.exp (j:ℝ)=Real.exp 1^j := by
  simpa using Real.exp_nat_mul 1 j

def qD (j : ℕ) := (point j:ℝ)/(Real.exp 1)^j

theorem qE : Tendsto qD atTop (𝓝 qx) := by
  have hr : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have h1:=tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h0:=tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have bound : Tendsto (fun j : ℕ => ((j:ℝ)+1)/Real.exp 1^j) atTop (𝓝 0) := by
    simpa only [add_div,pow_one,pow_zero,zero_add] using h1.add h0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) bound
  have hp : 0 < Real.exp 1^j := pow_pos (Real.exp_pos _) _
  have he:=qB j
  rw [qC] at he
  rw [Real.norm_eq_abs]
  change |(point j:ℝ)/Real.exp 1^j-qx|≤_
  rw [show (point j:ℝ)/Real.exp 1^j-qx=((point j:ℝ)-qx*Real.exp 1^j)/Real.exp 1^j by
    field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right he hp.le

theorem qF : Tendsto (fun j : ℕ => (point (j+1):ℝ)/(point j:ℝ)) atTop (𝓝 (Real.exp 1)) := by
  have hn:=qE
  have hs : Tendsto (fun j : ℕ => qD (j+1)) atTop (𝓝 qx) :=
    hn.comp (tendsto_add_atTop_nat 1)
  have h:=(hs.div hn qy.ne').const_mul (Real.exp 1)
  rw [div_self qy.ne',mul_one] at h
  apply h.congr'
  filter_upwards with j
  have hp : (point j:ℝ)≠0 := by exact_mod_cast (q9 j).ne'
  have he := (Real.exp_pos 1).ne'
  change Real.exp 1*(qD (j+1)/qD j)=_
  unfold qD
  rw [pow_succ]
  field_simp

theorem brockhaus_fixed_points : fixedPts.Infinite ∧
    Tendsto (fun k : ℕ => (a (k+1):ℝ)/(a k:ℝ)) atTop (𝓝 (Real.exp 1)) := by
  refine ⟨qv,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [qw] using qF

end
end Conjectures.Brockhaus

theorem OMA.solution : type_of% @OMA.S_oeis_a114726.main := Conjectures.Brockhaus.brockhaus_fixed_points
