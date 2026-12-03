import OMAStatements.S_mo_495085
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.List.Range
import Mathlib.Tactic
open Filter
open scoped Topology
namespace J495085

lemma mass_nil : OMA.S_mo_495085.mass [] = 0 := rfl
lemma mass_cons (x : ℝ) (v : List ℝ) : OMA.S_mo_495085.mass (x :: v) = x^2+OMA.S_mo_495085.mass v := rfl
lemma mass_nonneg (v : List ℝ) : 0 ≤ OMA.S_mo_495085.mass v := by
  induction v with
  | nil => simp [OMA.S_mo_495085.mass]
  | cons x v ih => rw [mass_cons]; positivity
lemma mass_append (v w : List ℝ) : OMA.S_mo_495085.mass (v++w) = OMA.S_mo_495085.mass v+OMA.S_mo_495085.mass w := by simp [OMA.S_mo_495085.mass]
lemma mass_replicate (n : ℕ) : OMA.S_mo_495085.mass (List.replicate n (0:ℝ)) = 0 := by simp [OMA.S_mo_495085.mass]
lemma energy_of_mass_zero (c : ℝ) (k : ℕ) (v : List ℝ) (hz : OMA.S_mo_495085.mass v = 0) : OMA.S_mo_495085.energy c k v = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons x v ih =>
    rw [mass_cons] at hz
    have hx : x = 0 := by nlinarith [mass_nonneg v,sq_nonneg x]
    have hv : OMA.S_mo_495085.mass v = 0 := by simpa [hx] using hz
    simp [OMA.S_mo_495085.energy,hx,ih _ hv]
lemma energy_lower (c b : ℝ) (k : ℕ) (v : List ℝ)
    (hd : ∀ i < v.length, b ≤ ((k+i : ℕ) : ℝ)*c) :
    (b-2)*OMA.S_mo_495085.mass v+(v.headD 0)^2 ≤ OMA.S_mo_495085.energy c k v := by
  induction v generalizing k with
  | nil => simp [OMA.S_mo_495085.mass,OMA.S_mo_495085.energy]
  | cons x v ih =>
    have h0 : b ≤ (k : ℝ)*c := by simpa using hd 0 (by simp)
    have hs : ∀ i < v.length, b ≤ ((k+1+i : ℕ) : ℝ)*c := by
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hd (i+1) (by simpa using Nat.succ_lt_succ hi)
    have hv := ih (k+1) hs
    have hp := mul_nonneg (sub_nonneg.mpr h0) (sq_nonneg x)
    have hsq := sq_nonneg (x+v.headD 0)
    simp only [mass_cons,List.headD_cons,OMA.S_mo_495085.energy]
    nlinarith
lemma energy_append (c : ℝ) (k : ℕ) (v w : List ℝ) :
    OMA.S_mo_495085.energy c k (v++w) = OMA.S_mo_495085.energy c k v+OMA.S_mo_495085.energy c (k+v.length) w + 2*v.getLastD 0*w.headD 0 := by
  induction v generalizing k with
  | nil => simp [OMA.S_mo_495085.energy]
  | cons x v ih =>
    cases v with
    | nil => simp [OMA.S_mo_495085.energy]; ring
    | cons y v =>
      have hh := ih (k+1)
      simp only [List.cons_append,OMA.S_mo_495085.energy,List.headD_cons,List.length_cons,List.getLastD_cons] at hh ⊢
      rw [hh]
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      ring
lemma padding_mass (v : List ℝ) (n : ℕ) : OMA.S_mo_495085.mass (v++List.replicate n 0) = OMA.S_mo_495085.mass v := by
  simp only [mass_append,mass_replicate,add_zero]
lemma padding_energy (c : ℝ) (k : ℕ) (v : List ℝ) (n : ℕ) :
    OMA.S_mo_495085.energy c k (v++List.replicate n 0) = OMA.S_mo_495085.energy c k v := by
  rw [energy_append,energy_of_mass_zero c (k+v.length) _ (mass_replicate n)]
  cases n <;> simp [List.replicate_succ]
lemma last_sq_le_mass (v : List ℝ) : (v.getLastD 0)^2 ≤ OMA.S_mo_495085.mass v := by
  induction v with
  | nil => simp [OMA.S_mo_495085.mass]
  | cons x v ih =>
    cases v with
    | nil => simp [OMA.S_mo_495085.mass]
    | cons y v => simp only [List.getLastD_cons,mass_cons] at *; nlinarith [sq_nonneg x]
lemma head_sq_le_mass (v : List ℝ) : (v.headD 0)^2 ≤ OMA.S_mo_495085.mass v := by
  cases v with
  | nil => simp [OMA.S_mo_495085.mass]
  | cons x v => simpa only [List.headD_cons,mass_cons] using le_add_of_nonneg_right (mass_nonneg v)

lemma head_replicate_zero (n : ℕ) : (List.replicate n (0:ℝ)).head?.getD 0 = 0 := by
  cases n <;> rfl
lemma ray_nonempty (c : ℝ) (n : ℕ) : (OMA.S_mo_495085.RayleighValues c n).Nonempty := by
  refine ⟨0,1::List.replicate n 0,by simp,?_,?_⟩
  · simp [OMA.S_mo_495085.mass]
  · simp [OMA.S_mo_495085.energy,energy_of_mass_zero c 1 _ (mass_replicate n),head_replicate_zero]
lemma ray_bdd (c : ℝ) (n : ℕ) : BddBelow (OMA.S_mo_495085.RayleighValues c n) := by
  refine ⟨-((n+1:ℕ):ℝ)*|c|-2,?_⟩
  rintro q ⟨v,hv,hp,rfl⟩
  apply (le_div_iff₀ hp).mpr
  have hd : ∀ i < v.length, -((n+1:ℕ):ℝ)*|c| ≤ ((0+i:ℕ):ℝ)*c := by
    intro i hi
    have hi' : (i:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (hv ▸ hi).le
    have hic : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have hm := mul_le_mul_of_nonneg_left (neg_abs_le c) hic
    simp only [Nat.zero_add]
    nlinarith [abs_nonneg c]
  have he := energy_lower c (-((n+1:ℕ):ℝ)*|c|) 0 v hd
  nlinarith [sq_nonneg (v.headD 0)]
lemma smallest_le_zero (c : ℝ) (n : ℕ) : OMA.S_mo_495085.smallest c n ≤ 0 := by
  apply csInf_le (ray_bdd c n)
  refine ⟨1::List.replicate n 0,by simp,by simp [OMA.S_mo_495085.mass],?_⟩
  simp [OMA.S_mo_495085.energy,energy_of_mass_zero c 1 _ (mass_replicate n),head_replicate_zero]
lemma ray_pad {c : ℝ} {n m : ℕ} (hnm : n ≤ m) : OMA.S_mo_495085.RayleighValues c n ⊆ OMA.S_mo_495085.RayleighValues c m := by
  rintro q ⟨v,hv,hp,hq⟩
  refine ⟨v++List.replicate (m-n) 0,?_,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,hv]; omega
  · simpa only [padding_mass] using hp
  · simpa only [padding_mass,padding_energy] using hq
lemma smallest_anti (c : ℝ) : Antitone (OMA.S_mo_495085.smallest c) := by
  intro n m hnm
  exact csInf_le_csInf (ray_bdd c m) (ray_nonempty c n) (ray_pad hnm)
lemma smallest_lower {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : -2 ≤ OMA.S_mo_495085.smallest c n := by
  apply le_csInf (ray_nonempty c n)
  rintro q ⟨v,hv,hp,rfl⟩
  apply (le_div_iff₀ hp).mpr
  have he := energy_lower c 0 0 v (by intro i hi; positivity)
  nlinarith [sq_nonneg (v.headD 0)]
lemma quotient_bound (c : ℝ) (n : ℕ) (v : List ℝ) (hv : v.length ≤ n+1) :
    OMA.S_mo_495085.smallest c n * OMA.S_mo_495085.mass v ≤ OMA.S_mo_495085.energy c 0 v := by
  rcases eq_or_lt_of_le (mass_nonneg v) with hz | hp
  · have hm : OMA.S_mo_495085.mass v = 0 := hz.symm
    rw [hm,energy_of_mass_zero c 0 v hm,mul_zero]
  · have hm := padding_mass v (n+1-v.length)
    have he := padding_energy c 0 v (n+1-v.length)
    have hq : OMA.S_mo_495085.energy c 0 v / OMA.S_mo_495085.mass v ∈ OMA.S_mo_495085.RayleighValues c n := by
      refine ⟨v++List.replicate (n+1-v.length) 0,?_,by rwa [hm],by rw [hm,he]⟩
      simp only [List.length_append,List.length_replicate]
      omega
    exact (le_div_iff₀ hp).mp (csInf_le (ray_bdd c n) hq)

lemma append_lower {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hd : 0 < ((n+1:ℕ):ℝ)*c-2) (p t : List ℝ) (hp : p.length = n+1) :
    (OMA.S_mo_495085.smallest c n - (((n+1:ℕ):ℝ)*c-2)⁻¹)*OMA.S_mo_495085.mass (p++t) ≤ OMA.S_mo_495085.energy c 0 (p++t) := by
  let d : ℝ := ((n+1:ℕ):ℝ)*c-2
  have hdp : 0 < d := hd
  have he := energy_lower c (((n+1:ℕ):ℝ)*c) (n+1) t (by
    intro i hi
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hc.le
    push_cast
    nlinarith)
  have hE : d*OMA.S_mo_495085.mass t ≤ OMA.S_mo_495085.energy c (n+1) t := by
    dsimp [d]
    nlinarith [sq_nonneg (t.headD 0)]
  have hy : -(p.getLastD 0)^2/d ≤ d*(t.headD 0)^2+2*p.getLastD 0*t.headD 0 := by
    apply (div_le_iff₀ hdp).mpr
    nlinarith [sq_nonneg (p.getLastD 0+d*t.headD 0)]
  have hm := mul_le_mul_of_nonneg_left (head_sq_le_mass t) hdp.le
  have hl := div_le_div_of_nonneg_right (last_sq_le_mass p) hdp.le
  have hpre := quotient_bound c n p hp.le
  have hneg : (OMA.S_mo_495085.smallest c n-d⁻¹)*OMA.S_mo_495085.mass t ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (mass_nonneg t)
    exact sub_nonpos.mpr ((smallest_le_zero c n).trans (inv_nonneg.mpr hdp.le))
  rw [energy_append,mass_append,hp,Nat.zero_add]
  change (OMA.S_mo_495085.smallest c n-d⁻¹)*(OMA.S_mo_495085.mass p+OMA.S_mo_495085.mass t) ≤
    OMA.S_mo_495085.energy c 0 p+OMA.S_mo_495085.energy c (n+1) t+2*p.getLastD 0*t.headD 0
  simp only [div_eq_mul_inv] at hy hl
  nlinarith
lemma cutoff_lower {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hd : 0 < ((n+1:ℕ):ℝ)*c-2) (v : List ℝ) :
    (OMA.S_mo_495085.smallest c n-(((n+1:ℕ):ℝ)*c-2)⁻¹)*OMA.S_mo_495085.mass v ≤ OMA.S_mo_495085.energy c 0 v := by
  by_cases hlen : v.length ≤ n+1
  · have he := quotient_bound c n v hlen
    have hx := mul_nonneg (inv_nonneg.mpr hd.le) (mass_nonneg v)
    nlinarith
  · have hp : (v.take (n+1)).length = n+1 := by
      rw [List.length_take,Nat.min_eq_left (by omega)]
    simpa only [List.take_append_drop] using
      append_lower hc n hd (v.take (n+1)) (v.drop (n+1)) hp
lemma positive_case {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, Tendsto (OMA.S_mo_495085.smallest c) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 < (n+1:ℝ)*c →
        OMA.S_mo_495085.smallest c n-((n+1:ℝ)*c-2)⁻¹ ≤ L ∧ L ≤ OMA.S_mo_495085.smallest c n := by
  have hb : BddBelow (Set.range (OMA.S_mo_495085.smallest c)) := ⟨-2,by rintro x ⟨n,rfl⟩; exact smallest_lower hc.le n⟩
  refine ⟨⨅ n, OMA.S_mo_495085.smallest c n,tendsto_atTop_ciInf (smallest_anti c) hb,?_⟩
  intro n hn
  have hd : 0 < ((n+1:ℕ):ℝ)*c-2 := by push_cast; linarith
  refine ⟨?_,ciInf_le hb n⟩
  change OMA.S_mo_495085.smallest c n-((n+1:ℝ)*c-2)⁻¹ ≤ sInf (Set.range (OMA.S_mo_495085.smallest c))
  apply le_csInf (Set.range_nonempty _)
  rintro x ⟨m,rfl⟩
  apply le_csInf (ray_nonempty c m)
  rintro q ⟨v,hv,hp,rfl⟩
  apply (le_div_iff₀ hp).mpr
  simpa only [Nat.cast_add,Nat.cast_one] using cutoff_lower hc n hd v
lemma last_unit (c : ℝ) (n : ℕ) : OMA.S_mo_495085.smallest c n ≤ (n:ℝ)*c := by
  apply csInf_le (ray_bdd c n)
  refine ⟨List.replicate n 0++[1],by simp,?_,?_⟩
  · simp [mass_append,mass_replicate,OMA.S_mo_495085.mass]
  · have hh : (List.replicate n (0:ℝ)).getLastD 0 = 0 := by
      have h := last_sq_le_mass (List.replicate n 0)
      rw [mass_replicate] at h
      nlinarith [sq_nonneg ((List.replicate n (0:ℝ)).getLastD 0)]
    rw [List.getLastD_eq_getLast?] at hh
    simp [energy_append,mass_append,mass_replicate,OMA.S_mo_495085.mass,
      energy_of_mass_zero c 0 _ (mass_replicate n),OMA.S_mo_495085.energy,hh]
lemma negative_case {c : ℝ} (hc : c < 0) : Tendsto (OMA.S_mo_495085.smallest c) atTop atBot := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*c) atTop atBot :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_mul_const_of_neg hc
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [ht.eventually (eventually_le_atBot b)] with n hn
  exact (last_unit c n).trans hn
lemma mass_neg (v : List ℝ) : OMA.S_mo_495085.mass (v.map fun x => -x) = OMA.S_mo_495085.mass v := by
  simp [OMA.S_mo_495085.mass,List.map_map,Function.comp_def]
lemma head_neg (v : List ℝ) : (v.map fun x => -x).headD 0 = -v.headD 0 := by
  cases v <;> simp
lemma energy_neg (c : ℝ) (k : ℕ) (v : List ℝ) :
    OMA.S_mo_495085.energy c k (v.map fun x => -x) = OMA.S_mo_495085.energy c k v := by
  induction v generalizing k with
  | nil => rfl
  | cons x v ih => simp only [List.map_cons,OMA.S_mo_495085.energy,head_neg,ih]; ring
def alt : ℕ → List ℝ
  | 0 => []
  | n+1 => 1::(alt n).map (fun x => -x)
lemma alt_len (n : ℕ) : (alt n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [alt] using congrArg Nat.succ ih
lemma alt_mass (n : ℕ) : OMA.S_mo_495085.mass (alt n) = n := by
  induction n with
  | zero => simp [alt,OMA.S_mo_495085.mass]
  | succ n ih => simp [alt,mass_cons,mass_neg,ih]; ring
lemma alt_head (n : ℕ) : (alt (n+1)).headD 0 = 1 := rfl
lemma alt_energy (n k : ℕ) : OMA.S_mo_495085.energy 0 k (alt (n+1)) = -2*(n:ℝ) := by
  induction n generalizing k with
  | zero => simp [alt,OMA.S_mo_495085.energy]
  | succ n ih =>
    rw [alt,OMA.S_mo_495085.energy]
    simp only [mul_zero,zero_mul,zero_add,one_pow]
    rw [head_neg,alt_head,energy_neg,ih]
    push_cast
    ring
lemma zero_upper (n : ℕ) : OMA.S_mo_495085.smallest 0 n ≤ -2*(n:ℝ)/(n+1:ℝ) := by
  apply csInf_le (ray_bdd 0 n)
  refine ⟨alt (n+1),alt_len _,?_,?_⟩
  · rw [alt_mass]; positivity
  · rw [alt_mass,alt_energy]
    push_cast
    rfl
lemma zero_case : Tendsto (OMA.S_mo_495085.smallest 0) atTop (𝓝 (-2)) := by
  have hu : Tendsto (fun n : ℕ => -2*(n:ℝ)/(n+1:ℝ)) atTop (𝓝 (-2)) := by
    have ht := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1:ℝ)).const_mul (-2:ℝ)
    simpa only [mul_div_assoc,mul_one] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => smallest_lower le_rfl n) zero_upper
end J495085

theorem OMA.solution : type_of% @OMA.S_mo_495085.main := by
  exact ⟨fun c hc => J495085.negative_case hc,J495085.zero_case,
    fun c hc => J495085.positive_case hc⟩
