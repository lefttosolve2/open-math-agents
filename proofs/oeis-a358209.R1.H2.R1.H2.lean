import OMAReductions.R_oeis_a358209_R1_H2_R1

-- Step oeis-a358209.R1.H2.R1.H2
-- Credit: @billylubanski
/-! First fix the distinguished offsets modulo their respective prime squares.
Then add all the auxiliary congruences outside those offsets, preserving
admissibility at every prime dividing the final modulus. -/
namespace Mask358209
open Finset

lemma same_offset {k H : ℕ} {h : Fin k → ℕ} (hinj : Function.Injective h)
    (hh : ∀ i, h i ≤ H) {r n : ℕ} (hr : H < r) {i j : Fin k}
    (hi : r ∣ n + h i) (hj : r ∣ n + h j) : i = j := by
  have hm := Nat.ModEq.add_left_cancel' n (hi.modEq_zero_nat.trans hj.zero_modEq_nat)
  apply hinj
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((hh i).trans_lt hr),
    Nat.mod_eq_of_lt ((hh j).trans_lt hr)] using hm

lemma fresh_anchor {M r : ℕ} (hM : 0 < M) (hr : r.Prime) (hlt : M < r) (N H : ℕ) :
    ∃ C : ℕ, ∀ t : ℕ, N + M*(C + r^2*t) + H ≡ r [MOD r^2] := by
  have hc : M.Coprime (r^2) :=
    (hr.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hM h))).symm.pow_right _
  have : NeZero (r^2) := ⟨pow_ne_zero _ hr.ne_zero⟩
  let w : ZMod (r^2) := (M : ZMod (r^2))⁻¹ * ((r : ZMod (r^2)) - ↑(N+H : ℕ))
  refine ⟨w.val,fun t => (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have hz : ((r^2 : ℕ) : ZMod (r^2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  rw [show N+M*(w.val+r^2*t)+H = N+H+M*(w.val+r^2*t) by ring,
    Nat.cast_add,Nat.cast_mul M,Nat.cast_add w.val,Nat.cast_mul (r^2),hz,zero_mul,
    add_zero,ZMod.natCast_zmod_val]
  unfold w
  rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul]
  ring

lemma prepare_anchors {k p W H : ℕ} (hp : p.Prime) (hw : 0 < W)
    (h : Fin k → ℕ) (hinj : Function.Injective h)
    (hh : ∀ i, h i ≤ H) (hd : ∀ i, W ∣ h i) (I : Finset (Fin k)) :
    ∃ (q : Fin k → ℕ) (N M : ℕ), 0 < M ∧ W ∣ M ∧ N ≡ 1 [MOD W] ∧
      (∀ i ∈ I, (q i).Prime ∧ H < q i ∧ q i ≡ 1 [MOD p] ∧ q i ∣ M ∧
        ∀ t, N+M*t+h i ≡ q i [MOD q i ^ 2]) ∧
      ∀ r : ℕ, r.Prime → r ∣ M → ∀ t i, r ∣ N+M*t+h i → i ∈ I ∧ r = q i := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,1,W,hw,dvd_refl _,Nat.ModEq.refl _,by simp,?_⟩
    intro r hr hrW t i hr'
    have h1 := (Nat.dvd_add_iff_left (hrW.trans (hd i))).mpr hr'
    have h2 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hrW t)).mpr h1
    exact (hr.not_dvd_one h2).elim
  | @insert i I hi ih =>
    obtain ⟨q,N,M,hM,hW,hN,hdata,hguard⟩ := ih
    obtain ⟨r,hr,hrb,hrp⟩ := Nat.exists_prime_gt_modEq_one (max M H) hp.ne_zero
    obtain ⟨C,hC⟩ := fresh_anchor hM hr (by omega) N (h i)
    let q' (j : Fin k) := if j = i then r else q j
    have he (t : ℕ) : N+M*C+(M*r^2)*t = N+M*(C+r^2*t) := by ring
    refine ⟨q',N+M*C,M*r^2,Nat.mul_pos hM (pow_pos hr.pos _),dvd_mul_of_dvd_left hW _,
      ?_,?_,?_⟩
    · exact ((dvd_mul_of_dvd_left hW C).modEq_zero_nat.add_left N).trans (by simpa using hN)
    · intro j hj
      by_cases hji : j = i
      · subst j
        simp only [q',if_true]
        exact ⟨hr,by omega,hrp,dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2≠0)) _,
          fun t => by rw [he]; exact hC t⟩
      obtain ⟨hq,hqb,hqp,hqm,hqt⟩ := hdata j ((mem_insert.mp hj).resolve_left hji)
      simp only [q',if_neg hji]
      exact ⟨hq,hqb,hqp,dvd_mul_of_dvd_left hqm _,fun t => by rw [he]; exact hqt _⟩
    intro l hl hld t j hdj
    rw [he] at hdj
    rcases hl.dvd_mul.mp hld with h | h
    · obtain ⟨hmem,heq⟩ := hguard l hl h _ j hdj
      have hne : j ≠ i := by rintro rfl; contradiction
      exact ⟨mem_insert_of_mem hmem,by simp [q',hne,heq]⟩
    have hlr := (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow h)
    subst l
    have hr' := ((hC t).dvd_iff (dvd_pow_self r (by decide : 2≠0))).mpr (dvd_refl _)
    have hji := same_offset hinj hh (show H < r by omega) hdj hr'
    subst j
    exact ⟨mem_insert_self _ _,by simp [q']⟩

end Mask358209

namespace Mask358209

theorem fresh_gap {p M A y H : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hM : 0 < M)
    (hA : 0 < A) (_hy : 0 < y) (hyH : y ≤ A * H) (N : ℕ) :
    ∃ r C : ℕ, r.Prime ∧ M < r ∧ p ∣ r + 1 ∧ ∀ t : ℕ,
      let n := N + M * (C + r^2 * t)
      r ∣ A*n + y ∧ ¬r^2 ∣ A*n + y ∧ ∀ h ≤ H, y ≠ A*h → ¬r ∣ n+h := by
  have hco : (p-1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun h =>
      (show p-1 < p by omega).not_ge (Nat.le_of_dvd (by omega) h)).symm
  obtain ⟨r,hr,hrp,he⟩ := Nat.forall_exists_prime_gt_and_modEq (max M (max A (A*H))) hp.ne_zero hco
  have hrM : M < r := by omega
  have hrA : A < r := by omega
  have hrH : A*H < r := by omega
  have hpr : p ∣ r+1 := by
    have h := he.add_right 1
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact (h.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hcop : (A*M).Coprime (r^2) :=
    ((hrp.coprime_iff_not_dvd.mpr (fun hd => hrA.not_ge (Nat.le_of_dvd hA hd))).symm.mul_left
      (hrp.coprime_iff_not_dvd.mpr (fun hd => hrM.not_ge (Nat.le_of_dvd hM hd))).symm).pow_right 2
  have : NeZero (r^2) := ⟨pow_ne_zero _ hrp.ne_zero⟩
  let w : ZMod (r^2) := (↑(A*M : ℕ))⁻¹ * ((r : ZMod (r^2)) - ↑(A*N + y : ℕ))
  refine ⟨r,w.val,hrp,hrM,hpr,?_⟩
  intro t
  let n := N + M * (w.val + r^2*t)
  have hx : A*n + y ≡ r [MOD r^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hz : ((r^2 : ℕ) : ZMod (r^2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    rw [show A*n+y = A*N+y+(A*M)*(w.val+r^2*t) by unfold n; ring,
      Nat.cast_add,Nat.cast_mul (A*M),Nat.cast_add w.val,Nat.cast_mul (r^2),hz,zero_mul,add_zero,ZMod.natCast_zmod_val]
    unfold w
    rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ hcop,one_mul]
    ring
  have hd : r ∣ A*n+y := (hx.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr (dvd_refl _)
  have hnot : ¬ r^2 ∣ A*n+y := by
    intro ha
    have hle := Nat.le_of_dvd hrp.pos ((hx.dvd_iff (dvd_refl _)).mp ha)
    nlinarith [hrp.one_lt]
  refine ⟨hd,hnot,?_⟩
  intro h hh hne hd'
  have hb : r ∣ A*n + A*h := by rw [← mul_add]; exact dvd_mul_of_dvd_right hd' _
  have hmod : y ≡ A*h [MOD r] :=
    Nat.ModEq.add_left_cancel' (A*n) (hd.modEq_zero_nat.trans hb.zero_modEq_nat)
  have hh' : A*h < r := (Nat.mul_le_mul_left A hh).trans_lt hrH
  exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hyH.trans_lt hrH),
    Nat.mod_eq_of_lt hh'] using hmod)

end Mask358209


namespace Mask358209

lemma admissible {k M : ℕ} {g b : Fin k → ℕ} (hw : k.factorial ∣ M) (hg : ∀ i, g i ∣ M)
    (hfixed : ∀ r : ℕ, r.Prime → r ∣ M → ∀ t : ℕ, ∀ i, ¬ r ∣ g i * t + b i) :
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ i, ¬ r ∣ g i * t + b i := by
  intro r hr
  by_cases h : r ∣ M
  · exact ⟨0,hfixed r hr h 0⟩
  have hkr : k < r := lt_of_not_ge fun hle =>
    h (dvd_trans (Nat.dvd_factorial hr.pos hle) hw)
  have : Fact r.Prime := ⟨hr⟩
  by_contra! hf
  choose I hI using fun x : Fin r => hf x.val
  have he (x : Fin r) :
      (g (I x) : ZMod r) * (x.val : ZMod r) + (b (I x) : ZMod r) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (g (I x) * x.val + b (I x)) r).mpr (hI x)
  have hinj : Function.Injective I := by
    intro x y hxy
    have hx := he x
    rw [hxy] at hx
    have hn : (g (I y) : ZMod r) ≠ 0 := fun hz =>
      h (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp hz) (hg _))
    have heq : (x.val : ZMod r) = (y.val : ZMod r) :=
      mul_left_cancel₀ hn (add_right_cancel (hx.trans (he y).symm))
    apply Fin.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]
      using congrArg ZMod.val heq
  have hcard := Fintype.card_le_of_injective I hinj
  simp only [Fintype.card_fin] at hcard
  exact hkr.not_ge hcard

end Mask358209

namespace Mask358209
open Finset

lemma prepare_gaps {k p H M : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hM : 0 < M)
    (h : Fin k → ℕ) (hh : ∀ i, h i ≤ H) (N : ℕ) (F : Finset (ℕ × ℕ)) :
    ∃ R C : ℕ, 0 < R ∧
      (∀ r : ℕ, r.Prime → r ∣ R → ∀ t i, ¬r ∣ N+M*(C+R*t)+h i) ∧
      ∀ a ∈ F, 0 < a.1 → 0 < a.2 → a.2 ≤ a.1 * H → (∀ i, a.2 ≠ a.1*h i) →
        ∀ t : ℕ, ∃ r : ℕ, r.Prime ∧ p ∣ r+1 ∧
          r ∣ a.1*(N+M*(C+R*t))+a.2 ∧ ¬r^2 ∣ a.1*(N+M*(C+R*t))+a.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,0,one_pos,fun r hr h => (hr.not_dvd_one h).elim,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨R,C,hR,hr,hforce⟩ := ih
    by_cases ok : 0 < a.1 ∧ 0 < a.2 ∧ a.2 ≤ a.1 * H ∧ ∀ i, a.2 ≠ a.1*h i
    · obtain ⟨h1,h2,h3,h4⟩ := ok
      obtain ⟨l,E,hl,_,hpl,hnew⟩ := fresh_gap hp hp2 (Nat.mul_pos hM hR) h1 h2 h3 (N+M*C)
      have eqn (t : ℕ) :
          N+M*(C+R*E+R*l^2*t) = N+M*C+M*R*(E+l^2*t) := by ring
      have eqn' (t : ℕ) : C+R*E+R*l^2*t = C+R*(E+l^2*t) := by ring
      refine ⟨R*l^2,C+R*E,Nat.mul_pos hR (pow_pos hl.pos _),?_,?_⟩
      · intro r hr' hd t i
        rcases hr'.dvd_mul.mp hd with hd | hd
        · rw [eqn']
          exact hr r hr' hd _ i
        have hrl := (Nat.prime_dvd_prime_iff_eq hr' hl).mp (hr'.dvd_of_dvd_pow hd)
        rw [hrl,eqn]
        exact (hnew t).2.2 _ (hh i) (h4 i)
      intro b hb hb1 hb2 hb3 hb4 t
      rcases mem_insert.mp hb with rfl | hold
      · rw [eqn]
        exact ⟨l,hl,hpl,(hnew t).1,(hnew t).2.1⟩
      rw [eqn']
      exact hforce b hold hb1 hb2 hb3 hb4 _
    · refine ⟨R,C,hR,hr,?_⟩
      intro b hb h1 h2 h3 h4
      rcases mem_insert.mp hb with rfl | hold
      · exact (ok ⟨h1,h2,h3,h4⟩).elim
      exact hforce b hold h1 h2 h3 h4

end Mask358209


open OMA.R_oeis_a358209_R1_H2_R1 Mask358209 Finset

theorem OMA.solution : OMA.R_oeis_a358209_R1_H2_R1.H2 := by
  classical
  intro p k hp hp2
  let W := p*k.factorial
  have hw : 0 < W := Nat.mul_pos hp.pos (Nat.factorial_pos _)
  let h (i : Fin k) := W * (i.val+1)
  let H := W*k
  have hh (i : Fin k) : h i ≤ H := Nat.mul_le_mul_left W i.isLt
  have hinj : Function.Injective h := by
    intro i j he
    exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hw he))
  have hdiv (i : Fin k) : W ∣ h i := dvd_mul_right _ _
  obtain ⟨q,N,M,hM,hW,hN,hdata,hguard⟩ :=
    prepare_anchors hp hw h hinj hh hdiv univ
  simp only [mem_univ,true_implies,true_and] at hdata hguard
  have hq (i : Fin k) := (hdata i).1
  have hm (i : Fin k) := (hdata i).2.2.2.1
  have hres (i : Fin k) := (hdata i).2.2.2.2
  have hnum (i : Fin k) (t : ℕ) : q i ∣ N+M*t+h i :=
    ((hres i t).dvd_iff (dvd_pow_self (q i) (by decide : 2 ≠ 0))).mpr (dvd_refl _)
  have hqi : Function.Injective q := by
    intro i j he
    exact same_offset hinj hh (hdata i).2.1 (hnum i 0) (by rw [he]; exact hnum j 0)
  let A (s : Finset (Fin k)) := ∏ j ∈ s, q j ^ (p-2)
  let F : Finset (ℕ × ℕ) :=
    (univ : Finset (Finset (Fin k))).biUnion fun s =>
      (Icc 1 (A s * H)).image (fun y => (A s,y))
  obtain ⟨R,C,hR,havoid,hgap⟩ := prepare_gaps hp hp2 hM h hh N F
  let g (i : Fin k) := (M*R)/q i
  let b (i : Fin k) := (N+M*C+h i)/q i
  have hg (i : Fin k) : q i*g i = M*R :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_left (hm i) R)
  have hb (i : Fin k) : q i*b i = N+M*C+h i := Nat.mul_div_cancel' (hnum i C)
  have hrow (t : ℕ) (i : Fin k) :
      N+M*(C+R*t)+h i = q i*(g i*t+b i) := by
    rw [Nat.mul_add (q i),← Nat.mul_assoc,hg,hb]
    ring
  have hMR := Nat.mul_pos hM hR
  have hfixed (r : ℕ) (hr : r.Prime) (hd : r ∣ M*R) (t : ℕ) (i : Fin k) :
      ¬ r ∣ g i*t+b i := by
    intro he
    have hd' : r ∣ N+M*(C+R*t)+h i := by
      rw [hrow]
      exact dvd_mul_of_dvd_right he _
    rcases hr.dvd_mul.mp hd with hdM | hdR
    · have heq := hguard r hr hdM _ i hd'
      subst r
      have hs : q i^2 ∣ N+M*(C+R*t)+h i := by
        rw [hrow,sq]
        exact Nat.mul_dvd_mul_left _ he
      have hle := Nat.le_of_dvd (hq i).pos (((hres i (C+R*t)).dvd_iff (dvd_refl _)).mp hs)
      nlinarith [(hq i).one_lt]
    exact havoid r hr hdR t i hd'
  refine ⟨g,b,h,q,H,?_,?_,?_,hinj,hqi,?_,?_⟩
  · intro i
    exact Nat.div_pos (Nat.le_of_dvd hMR (dvd_mul_of_dvd_left (hm i) R)) (hq i).pos
  · intro i j hne he
    have heq : M*R*(N+M*C+h j) = M*R*(N+M*C+h i) := by
      calc
        _ = q i*q j*(g i*b j) := by rw [← hg i,← hb j]; ring
        _ = q i*q j*(g j*b i) := by rw [he]
        _ = _ := by rw [← hg j,← hb i]; ring
    exact hne (hinj (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hMR heq.symm)))
  · apply admissible (dvd_mul_of_dvd_left ((dvd_mul_left k.factorial p).trans hW) R) _ hfixed
    exact fun i => Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left (hm i) R)
  · exact fun i => ⟨Nat.mul_pos hw (Nat.succ_pos _),hh i,hq i,(hdata i).2.2.1⟩
  intro t
  have hlt : t ≤ N+M*(C+R*t) :=
    (Nat.le_mul_of_pos_left _ hR).trans ((Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left _ _)))
  refine ⟨_,hlt,?_,?_⟩
  · intro i
    refine ⟨hrow t i,?_,fun j => hfixed (q j) (hq j) (dvd_mul_of_dvd_left (hm j) R) t i⟩
    have hpW : p ∣ W := dvd_mul_right _ _
    have h1 := ((hN.of_dvd hpW).add
      (dvd_mul_of_dvd_left (hpW.trans hW) (C+R*t)).modEq_zero_nat).add
        (hpW.trans (hdiv i)).modEq_zero_nat
    rw [hrow] at h1
    have h2 := ((hdata i).2.2.1.mul_right (g i*t+b i)).symm.trans h1
    simpa using h2
  intro s _ y hy hyH hne
  have ha : 0 < A s := prod_pos (fun i _ => pow_pos (hq i).pos _)
  have hmem : (A s,y) ∈ F := mem_biUnion.mpr
    ⟨s,mem_univ _,mem_image.mpr ⟨y,mem_Icc.mpr ⟨hy,hyH⟩,rfl⟩⟩
  exact hgap _ hmem ha hy hyH hne t
