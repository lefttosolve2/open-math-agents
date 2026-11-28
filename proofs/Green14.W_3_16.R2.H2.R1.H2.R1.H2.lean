import OMAReductions.R_Green14_W_3_16_R2_H2_R1_H2_R1

/- A kernel-checked palindromic certificate on 0..237 for the r = 113 case
of the reduction. The checker (bitmask Blue/SoundTab geometry, 16-AP branching
walk and blue-accumulating trials) and 238-position board are adapted from
proofs/Green14.W_3_16.R2.H2.R1.H2.R1.H1.lean (which adapts Szymon Prajs's
(3,15) verifier). The r = 113 branching moves and trials were computed afresh. -/

namespace OMA.Pal16TailH2

private def Wins (n : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15)*d < n ∧
    ∀ t ≤ (if b then 2 else 15), c (a+t*d) = b

private def foldPos (n x : Nat) := min x (n-1-x)

private theorem reflectAt {n : Nat} {c : Nat → Bool} (hs : ∀ x < n, c (n-1-x) = c x) {x} (hx : x < n) :
    c (foldPos n x) = c x := by
  unfold foldPos
  rcases le_total x (n-1-x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hs _ hx]

private def Blue (c : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → c i = false

private theorem blueZero (c : Nat → Bool) : Blue c 0 := by simp [Blue]
private theorem blueOr {c u v} (hu : Blue c u) (hv : Blue c v) : Blue c (u ||| v) := by
  intro i hi
  simp only [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hu i) (hv i)

private theorem blueSingle {c x} (hx : c x = false) : Blue c (1 <<< x) := by
  intro i hi
  have : x = i := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using hi
  simpa [← this] using hx

private def SoundTab (c : Nat → Bool) (tab : Nat → Nat → Nat) :=
  ∀ x y, c x = true → c y = true → Blue c (tab x y)

private def forced (n z : Nat) := 1 <<< foldPos n z

private theorem force_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x)
    {z : Nat} (hz : z<n) (hc : c z = false) : Blue c (forced n z) := by
  apply blueSingle
  rwa [reflectAt hs hz]

private theorem no_ap {n c} (hw : ¬ Wins n c) (a d : Nat) (hd : 0<d)
    (he : a+2*d<n) : ¬ (c a=true ∧ c (a+d)=true ∧ c (a+2*d)=true) := by
  rintro ⟨h0,h1,h2⟩
  apply hw
  refine ⟨true,a,d,hd,he,?_⟩
  intro t ht
  change t ≤ 2 at ht
  interval_cases t <;> simp_all

private def extend (n u v : Nat) :=
  if u<v then
    let d := v-u
    (if d≤u then forced n (u-d) else 0) |||
    (if v+d<n then forced n (v+d) else 0) |||
    (if d%2==0 then forced n (u+d/2) else 0)
  else 0

private theorem extend_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {u v : Nat} (hv : v<n) (hu' : c u=true) (hv' : c v=true) :
    Blue c (extend n u v) := by
  unfold extend
  split
  · rename_i huv
    dsimp only
    apply blueOr
    · apply blueOr
      · split
        · rename_i hlo
          apply force_ok hs (by omega)
          have h := no_ap hw (u-(v-u)) (v-u) (by omega) (by omega)
          simpa [show u-(v-u)+(v-u)=u by omega, show u-(v-u)+2*(v-u)=v by omega,
            hu',hv'] using h
        · exact blueZero c
      · split
        · rename_i he
          apply force_ok hs he
          have h := no_ap hw u (v-u) (by omega) (by omega)
          simpa [show u+(v-u)=v by omega,show u+2*(v-u)=v+(v-u) by omega,hu',hv'] using h
        · exact blueZero c
    · split
      · rename_i he
        have hm : (v-u)%2=0 := by simpa using he
        apply force_ok hs (by omega)
        have h := no_ap hw u ((v-u)/2) (by omega) (by omega)
        simpa [show u+2*((v-u)/2)=v by omega,hu',hv'] using h
      · exact blueZero c
  · exact blueZero c

private def pairBan (n x y : Nat) := extend n (min x y) (max x y)

private theorem pairBan_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x y : Nat} (hx : x<n) (hy : y<n) (hxc : c x=true) (hyc : c y=true) :
    Blue c (pairBan n x y) := by
  rcases le_total x y with h | h
  · simpa [pairBan,min_eq_left h,max_eq_right h] using extend_ok hs hw hy hxc hyc
  · simpa [pairBan,min_eq_right h,max_eq_left h] using extend_ok hs hw hx hyc hxc

/- If the two remaining terms reflect into one another, their common color
alone completes the red triple. The central point is the second exceptional
case and excludes every other reflected pair. -/
private def singleEnd (n x : Nat) :=
  let z := (x+n-1)/3
  if (x+n-1)%3==0 && z≠x && z<n then forced n z else 0

private theorem singleEnd_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x : Nat} (hx : x<n) (hr : c x=true) : Blue c (singleEnd n x) := by
  unfold singleEnd
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    let z := (x+n-1)/3
    have hz : z<n := h.2
    have hz' : 3*z=x+n-1 := by dsimp [z]; omega
    apply force_ok hs hz
    cases hc : c z with
    | false => rfl
    | true =>
      have hc' : c (n-1-z)=true := (hs z hz).trans hc
      by_cases hlt : x<z
      · have hn := no_ap hw x (z-x) (by omega) (by omega)
        exact (hn ⟨hr,by rwa [show x+(z-x)=z by omega],by rwa [show x+2*(z-x)=n-1-z by omega]⟩).elim
      · have hxz : x≠z := Ne.symm h.1.2
        have hn := no_ap hw (n-1-z) (x-z) (by omega) (by omega)
        exact (hn ⟨hc',by rwa [show n-1-z+(x-z)=z by omega],by rwa [show n-1-z+2*(x-z)=x by omega]⟩).elim
  · exact blueZero c

private def centerBan (n x : Nat) :=
  if 2*x+1=n then (1 <<< x)-1 else 0

private theorem centerBan_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x : Nat} (hr : c x=true) : Blue c (centerBan n x) := by
  unfold centerBan
  split
  · rename_i h
    intro i hi
    have hl : i<x := by simpa [Nat.shiftLeft_eq] using hi
    cases hc : c i with
    | false => rfl
    | true =>
      have hn := no_ap hw i (x-i) (by omega) (by omega)
      exact (hn ⟨hc, by rwa [show i+(x-i)=x by omega],
        by rw [show i+2*(x-i)=n-1-i by omega, hs i (by omega),hc]⟩).elim
  · exact blueZero c

private def geometry (n x y : Nat) :=
  if x<n && y<n then
    let m := n-1-y
    pairBan n x y ||| pairBan n x m ||| (if x==y then
      singleEnd n x ||| singleEnd n m ||| centerBan n x else 0)
  else 0

private theorem geometry_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c) :
    SoundTab c (geometry n) := by
  intro x y hxc hyc
  unfold geometry
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only
    have hm : n-1-y < n := by omega
    have hmc := (hs y h.2).trans hyc
    apply blueOr (blueOr (pairBan_ok hs hw h.1 h.2 hxc hyc)
      (pairBan_ok hs hw h.1 hm hxc hmc))
    split
    · exact blueOr (blueOr (singleEnd_ok hs hw h.1 hxc) (singleEnd_ok hs hw hm hmc))
        (centerBan_ok hs hw hxc)
    · exact blueZero c
  · exact blueZero c
private structure Board where
  width : Nat
  rows : Nat → Nat
  initial : Nat

private def cell (s : Board) (v x : Nat) :=
  if x < s.width then (v >>> (s.width*x)) &&& ((1 <<< s.width)-1) else 0

private def row (s : Board) (x : Nat) := if x < s.width then s.rows x else 0

private def checkedRow (n : Nat) (s : Board) (x : Nat) :=
  (List.range s.width).all fun y =>
    let m := cell s (s.rows x) y
    (m &&& geometry n x y) == m

private def checkedInitial (n : Nat) (s : Board) :=
  (List.range s.width).all fun x =>
    let m := cell s s.initial x
    (m &&& geometry n x x) == m

private def Compatible (s : Board) (c : Nat → Bool) (v : Nat) :=
  ∀ x, c x = true → Blue c (cell s v x)

private theorem blue_sub {c m g} (h : m &&& g = m) (hg : Blue c g) : Blue c m := by
  intro i hi
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hg i hi.2

private theorem row_compatible {n s c} (ht : SoundTab c (geometry n))
    (h : ∀ x < s.width, checkedRow n s x = true) {x} (hx : c x = true) :
    Compatible s c (row s x) := by
  intro y hy
  by_cases h1 : x<s.width
  · by_cases h2 : y<s.width
    · have hm := List.all_eq_true.mp (h x h1) y (List.mem_range.mpr h2)
      simpa only [row,if_pos h1] using blue_sub (beq_iff_eq.mp hm) (ht x y hx hy)
    · simp [cell,h2,blueZero]
  · simp [row,h1,cell,blueZero]

private theorem initial_compatible {n s c} (ht : SoundTab c (geometry n))
    (h : checkedInitial n s = true) : Compatible s c s.initial := by
  intro x hx
  by_cases h1 : x<s.width
  · have hm := List.all_eq_true.mp h x (List.mem_range.mpr h1)
    exact blue_sub (beq_iff_eq.mp hm) (ht x x hx hx)
  · simp [cell,h1,blueZero]

private theorem compatOr {s c a b} (ha : Compatible s c a) (hb : Compatible s c b) :
    Compatible s c (a ||| b) := by
  intro x hx
  by_cases h : x<s.width
  · simpa only [cell,if_pos h,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right] using
      blueOr (ha x hx) (hb x hx)
  · simp [cell,h,blueZero]
private def Hit (c : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ c i = true

private def without (m b : Nat) := Nat.xor m (Nat.land m b)

private theorem hit_without {c m b} (h : Hit c m) (hb : Blue c b) : Hit c (without m b) := by
  obtain ⟨i,hi,hc⟩ := h
  have hf : b.testBit i = false := by
    cases hx : b.testBit i <;> simp_all [Blue]
  exact ⟨i,by simp [without,Nat.testBit_xor,Nat.testBit_and,hi,hf],hc⟩

private def validMove (n v : Nat) :=
  let a := v % 256
  let d := (v >>> 8) % 16
  let m := v >>> 12
  0 < d && a+15*d < n && (List.range 16).all (fun t => m.testBit (foldPos n (a+t*d)))

private theorem validMove_hit {n v c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    (hv : validMove n v = true) : Hit c (v >>> 12) := by
  let a := v%256
  let d := (v >>> 8)%16
  have h : (0 < d ∧ a+15*d<n) ∧ ∀ t < 16, (v >>> 12).testBit (foldPos n (a+t*d)) = true := by
    simpa [validMove, a, d, List.all_eq_true] using hv
  by_contra! bad
  apply hw
  refine ⟨false,a,d,h.1.1,h.1.2,?_⟩
  intro t ht
  change t ≤ 15 at ht
  have hx : a+t*d<n := by have := Nat.mul_le_mul_right d ht; omega
  rw [← reflectAt hs hx]
  cases hc : c (foldPos n (a+t*d)) with
  | false => rfl
  | true => exact (bad ⟨_,h.2 t (by omega),hc⟩).elim

private def branches (child : Nat → Nat → Nat → Nat) (s : Board)
    (v : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, m, _, p => if m == 0 then p else 0
  | k+1, m, b, p =>
    if m == 0 then p else
      let x := (Nat.xor m (m-1)).log2
      let q := child (Nat.lor v (row s x)) (Nat.lor b (cell s v x)) p
      if q == 0 then 0 else
        branches child s v k (without m (1 <<< x)) (Nat.lor b (1 <<< x)) q

private theorem branches_ok {c : Nat → Bool} {s child}
    (ht : ∀ x, c x = true → Compatible s c (row s x))
    (hc : ∀ rs b p, (Compatible s c rs) → Blue c b → child rs b p = 0)
    {v} (hr : Compatible s c v) (k m b p : Nat)
    (hb : Blue c b) (hw : Hit c m) : branches child s v k m b p = 0 := by
  induction k generalizing m b p with
  | zero =>
    have hm : m≠0 := by rintro rfl; simpa [Hit] using hw
    simp [branches,hm]
  | succ k ih =>
    have hm : m≠0 := by rintro rfl; simpa [Hit] using hw
    rw [branches,if_neg (by simpa using hm)]
    dsimp only
    cases hx : c (Nat.xor m (m-1)).log2 with
    | false =>
      split
      · rfl
      · apply ih _ _ _ (blueOr hb (blueSingle hx)) (hit_without hw (blueSingle hx))
    | true =>
      let x := (Nat.xor m (m-1)).log2
      have hchild := hc (Nat.lor v (row s x)) (Nat.lor b (cell s v x)) p
        (compatOr hr (ht x hx)) (blueOr hb (hr x hx))
      split
      · rfl
      · rename_i h
        exact (h (beq_iff_eq.mpr hchild)).elim

private def walk (s : Board) (mask : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, v, b, p =>
    branches (walk s mask fuel) s v 16 (without (mask p) b) b (p+1)

private theorem walk_ok {s c} (ht : ∀ x, c x = true → Compatible s c (row s x))
    {mask : Nat → Nat} (hm : ∀ p, Hit c (mask p)) (fuel : Nat) (v b p)
    (hr : Compatible s c v) (hb : Blue c b) : walk s mask fuel v b p = 0 := by
  induction fuel generalizing v b p with
  | zero => rfl
  | succ fuel ih =>
    exact branches_ok ht ih hr _ _ b _ hb (hit_without (hm p) hb)


private def stripe (step len : Nat) := ((1 <<< (step*len))-1) / ((1 <<< step)-1)
private def stripes (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d =>
    let u := (d >>> 14) % 8
    let step := if u=0 then width-1 else if u=1 then width+1 else if u=2 then width-2
      else if u=3 then width+2 else if u=4 then 2*width-1 else if u=5 then 2*width+1
      else if u=6 then width else 1
    let m := stripe step ((d >>> 17)%128)
    Nat.lor (m <<< (d%16384)) (stripes width k (d >>> 24))


private def rw0 : Nat := stripes 119 5 0x769c597740ef7700ed76c07902004f
private def rw1 : Nat := stripes 119 7 0x236da769c5a72c16a754167770164044076054002
private def rw2 : Nat := stripes 119 8 0x236db749cd07541df7501db74c169040166040004060001
private def rw3 : Nat := stripes 119 10 0x4f663749cd173425775025272c1e10601de0201b5040079054075060006
private def rw4 : Nat := stripes 119 10 0x4f664729d477342cf7302c972c25908025604c0ee0540ec080008054002
private def rw5 : Nat := stripes 119 10 0x6f5ec729d4871434773034070c2d10a02ce04c16605407a0740740a000a
private def rw6 : Nat := stripes 119 11 0x6f5ed709dbe7143bf7103b770c3490c034602031b06c1650740eb0c000c074003
private def rw7 : Nat := stripes 119 10 0x8f575709dbf6f443771042e6ec3c10e03be06c1dd07407b0940730e000e
private def rw8 : Nat := stripes 119 10 0x8f5766e9e356f44af6f04a56ec43910043608c1dc0940ea100010094004
private def rw9 : Nat := stripes 119 11 0xaf4fe6e9e366d45276f051c6cc4b11204ae02048108c25409407c0b4072120012
private def rw10 : Nat := stripes 119 10 0xaf4ff6c9eac6d459f6d05936cc5291405260ac2530b40e91400140b4005
private def rw11 : Nat := stripes 119 10 0xcf4876c9ead6b46176d060a6ac5a116059e0ac2cb0b407d0d4071160016
private def rw12 : Nat := stripes 119 11 0xcf4886a9f236b468f6b06816ac6191806160205e70cc2ca0d40e81800180d4006
private def rw13 : Nat := stripes 119 10 0xef4106a9f246947076b06f868c6911a068e0cc3420d407e0f40701a001a
private def rw14 : Nat := stripes 119 10 0xef411689f9a69477f69076f68c7091c07060ec3410f40e71c001c0f4007
private def rw15 : Nat := stripes 119 11 0x10f399689f9b6747f76907e666c7811e077e02074d0ec3b90f407f11406f1e001e
private def rw16 : Nat := stripes 119 10 0x10f39a66a01167486f67085d66c7f92007f610c3b81140e6200020114008
private def rw17 : Nat := stripes 119 10 0x12f32266a0126548e76708d464c87122086e10c43011408013406e220022
private def rw18 : Nat := stripes 119 11 0x12f32364a08865495f65094b64c8e92408e60208b312c42f1340e5240024134009
private def rw19 : Nat := stripes 119 10 0x14f2ab64a0896349d76509c262c96126095e12c4a713408115406d260026
private def rw20 : Nat := stripes 119 10 0x14f2ac62a0ff634a4f630a3962c9d92809d614c4a61540e428002815400a
private def rw21 : Nat := stripes 119 11 0x16f23462a100614ac7630ab060ca512a0a4e020a1914c51e15408217406c2a002a
private def rw22 : Nat := stripes 119 10 0x16f23560a176614b3f610b2760cac92c0ac616c51d1740e32c002c17400b
private def rw23 : Nat := stripes 119 10 0x18f1bd60a1775f4bb7610b9e5ecb412e0b3e16c59517408319406b2e002e
private def rw24 : Nat := stripes 119 11 0x18f1be5ea1ed5f4c2f5f0c155ecbb9300bb6020b7f18c5941940e230003019400c
private def rw25 : Nat := stripes 119 10 0x1af1465ea1ee5d4ca75f0c8c5ccc31320c2e18c60c1940841b406a320032
private def rw26 : Nat := stripes 119 10 0x1af1475ca2645d4d1f5d0d035ccca9340ca61ac60b1b40e13400341b400d
private def rw27 : Nat := stripes 119 11 0x1cf0cf5ca2655b4d975d0d7a5acd21360d1e020ce51ac6831b40851d4069360036
private def rw28 : Nat := stripes 119 10 0x1cf0d05aa2db5b4e0f5b0df15acd99380d961cc6821d40e03800381d400e
private def rw29 : Nat := stripes 119 10 0x1ef0585aa2dc594e875b0e6858ce113a0e0e1cc6fa1d40861f40683a003a
private def rw30 : Nat := stripes 119 11 0x1ef05958a352594eff590edf58ce893c0e86020e4b1ec6f91f40df3c003c1f400f
private def rw31 : Nat := stripes 119 10 0x20efe158a353574f77590f5656cf013e0efe1ec7711f40872140673e003e
private def rw32 : Nat := stripes 119 10 0x20efe256a3c9574fef570fcd56cf79400f7620c7702140de400040214010
private def rw33 : Nat := stripes 119 11 0x22ef6a56a3ca55506757104454cff1420fee020fb120c7e8214088234066420042
private def rw34 : Nat := stripes 119 10 0x22ef6b54a4405550df5510bb54d06944106622c7e72340dd440044234011
private def rw35 : Nat := stripes 119 10 0x24eef354a44153515755113252d0e14610de22c85f234089254065460046
private def rw36 : Nat := stripes 119 11 0x24eef452a4b75351cf5311a952d15948115602111724c85e2540dc480048254012
private def rw37 : Nat := stripes 119 10 0x26ee7c52a4b851524753122050d1d14a11ce24c8d625408a2740644a004a
private def rw38 : Nat := stripes 119 10 0x26ee7d50a52e5152bf51129750d2494c124626c8d52740db4c004c274013
private def rw39 : Nat := stripes 119 11 0x28ee0550a52f4f533751130e4ed2c14e12be02127d26c94d27408b2940634e004e
private def rw40 : Nat := stripes 119 10 0x28ee064ea5a54f53af4f13854ed33950133628c94c2940da500050294014
private def rw41 : Nat := stripes 119 10 0x2aed8e4ea5a64d54274f13fc4cd3b15213ae28c9c429408c2b4062520052
private def rw42 : Nat := stripes 119 11 0x2aed8f4ca61c4d549f4d14734cd4295414260213e32ac9c32b40d95400542b4015
private def rw43 : Nat := stripes 119 10 0x2ced174ca61d4b55174d14ea4ad4a156149e2aca3b2b408d2d4061560056
private def rw44 : Nat := stripes 119 10 0x2ced184aa6934b558f4b15614ad5195815162cca3a2d40d85800582d4016
private def rw45 : Nat := stripes 119 11 0x2eeca04aa6944956074b15d848d5915a158e0215492ccab22d408e2f40605a005a
private def rw46 : Nat := stripes 119 10 0x2eeca148a70a49567f49164f48d6095c16062ecab12f40d75c005c2f4017
private def rw47 : Nat := stripes 119 10 0x30ec2948a70b4756f74916c646d6815e167e2ecb292f408f31405f5e005e
private def rw48 : Nat := stripes 119 11 0x2eeca346a78147576f47173d46d6f96016f60216af30cb282f41c5600060314018
private def rw49 : Nat := stripes 119 10 0x32ebb246a7824557e74717b444d77162176e30cba031409062006233405e
private def rw50 : Nat := stripes 119 10 0x32ebb344a7f845585f45182b44d7e96417e632cb9f3340d5640064334019
private def rw51 : Nat := stripes 119 11 0x34eb3b44a7f94358d74518a242d86166185e02181532cc1733409166006635405d
private def rw52 : Nat := stripes 119 10 0x34eb3c42a86f43594f43191942d8d96818d634cc163540d468006835401a
private def rw53 : Nat := stripes 119 10 0x36eac442a8704159c743199040d9516a194e34cc8e3540926a006a37405c
private def rw54 : Nat := stripes 119 11 0x36eac540a8e6415a3f411a0740d9c96c19c602197b36cc8d3740d36c006c37401b
private def rw55 : Nat := stripes 119 10 0x38ea4d40a8e73f5ab7411a7e3eda416e1a3e36cd053740936e006e39405b
private def rw56 : Nat := stripes 119 10 0x38ea4e3ea95d3f5b2f3f1af53edab9701ab638cd043940d270007039401c
private def rw57 : Nat := stripes 119 11 0x3ae9d63ea95e3d5ba73f1b6c3cdb31721b2e021ae138cd7c3940947200723b405a
private def rw58 : Nat := stripes 119 9 0x3ca9d43d5c1f3d1be376dba9741ba63acd7b3b40d17400743b401d
private def rw59 : Nat := stripes 119 10 0x3ca9d53ce95f3b5c973d1c5a3adc21761c1e3acdf33b40957600763d4059
private def rw60 : Nat := stripes 119 13 0x476633aaa4b3ce9603b5d0f3b1cd13adc99741c96021c473ccdf27401643d40d00440753d401e
private def rw61 : Nat := stripes 119 12 0x875753aaa4c3ee8e8395d873b1d4838dd11721d0e3cce6a7202523d40960840733f4058
private def rw62 : Nat := stripes 119 12 0xc748738aac23ee8e9395dff391dbf38dd89701d863ece697003403f40cf0c40713f401f
private def rw63 : Nat := stripes 119 13 0x10739938aac340e871375e77391e3636de016e1dfe021dad3ecee16e042e3f409710406f414057
private def rw64 : Nat := stripes 119 12 0x1472ab36ab3940e872375eef371ead36de796c1e7640cee06c051c4140ce14406d414020
private def rw65 : Nat := stripes 119 12 0x1871bd36ab3a42e7fa355f67371f2434def16a1eee40cf586a060a41409818406b434056
private def rw66 : Nat := stripes 119 13 0x1c70cf34abb042e7fb355fdf351f9b34df69681f66021f1342cf576806f84340cd1c4069434021
private def rw67 : Nat := stripes 119 12 0x206fe134abb144e78333605735201232dfe1661fde42cfcf6607e6434099204067454055
private def rw68 : Nat := stripes 119 12 0x246ef332ac2744e7843360cf33208932e05964205644cfce6408d44540cc244065454022
private def rw69 : Nat := stripes 119 13 0x286e0532ac2846e70c31614733210030e0d16220ce02207944d0466209c245409a284063474054
private def rw70 : Nat := stripes 119 12 0x2c6d1730ac9e46e70d3161bf31217730e14960214646d045600ab04740cb2c4061474023
private def rw71 : Nat := stripes 119 12 0x30ac9f306c2948e6952f62373121ee2ee1c15e21be46d0bd5e0b9e47409b30405f494053
private def rw72 : Nat := stripes 119 13 0x2ead15346b3b48e6962f62af2f22652ee2395c22360221df48d0bc5c0c8c4940ca34405d494024
private def rw73 : Nat := stripes 119 12 0x2ead16386a4d4ae61e2d63272f22dc2ce2b15a22ae48d1345a0d7a49409c38405b4b4052
private def rw74 : Nat := stripes 119 12 0x2cad8c3c695f4ae61f2d639f2d23532ce3295823264ad133580e684b40c93c40594b4025
private def rw75 : Nat := stripes 119 13 0x2cad8d4068714ce5a72b64172d23ca2ae3a156239e0223454ad1ab560f564b409d4040574d4051
private def rw76 : Nat := stripes 119 12 0x2aae034467834ce5a82b648f2b24412ae4195424164cd1aa5410444d40c84440554d4026
private def rw77 : Nat := stripes 119 12 0x2aae044866954ee5302965072b24b828e49152248e4cd2225211324d409e4840534f4050
private def rw78 : Nat := stripes 119 13 0x28ae7a27261c29657f4ee5314e652f28e5095025060224ab4cd29a5012204f40c74e40514f4027
private def rw79 : Nat := stripes 119 12 0x28ae7b2765f72925a626e5814e257e4ee5325064b94e130e4ed2994f413e4f409f50404f
private def rw80 : Nat := stripes 119 12 0x26aef127666f27261d26e5f94c25f650e4ba5463cb4c13fc50d2985140c654404d514028
private def rw81 : Nat := stripes 119 13 0x26aef22566e727269424e6714a266e02261152e4425862dd4a14ea50d3105140a053404e58404b
private def rw82 : Nat := stripes 119 12 0x24af6825675f25270b24e6e94826e652e4435c61ef4815d852d30f5340c55c4049534029
private def rw83 : Nat := stripes 119 12 0x24af692367d725278222e76146275e54e3cb6061014616c652d3875340a155404d604047
private def rw84 : Nat := stripes 119 13 0x22afdf23684f2327f922e7d94427d602277754e3cc6460134417b454d3865540c464404555402a
private def rw85 : Nat := stripes 119 12 0x22afe02168c723287020e85142284e56e354685f254218a254d3fe5540a257404c684043
private def rw86 : Nat := stripes 119 12 0x20b05621693f2128e720e8c94028c656e3556c5e3740199056d3fd5740c36c404157402b
private def rw87 : Nat := stripes 119 13 0x20b0571f69b721295e1ee9413e293e0228dd58e2dd705d493e1a7e56d4755740a359404b70403f
private def rw88 : Nat := stripes 119 12 0x1eb0cd1f6a2f1f29d51ee9b93c29b658e2de745c5b3c1b6c58d4745940c274403d59402c
private def rw89 : Nat := stripes 119 12 0x1eb0ce1d6aa71f2a4c1cea313a2a2e5ae2663a1c5a785b6d58d4ec5940a45b404a78403b
private def rw90 : Nat := stripes 119 13 0x1cb1441d6b1f1d2ac31ceaa9382aa6022a435ae267381d487c5a7f5ad4eb5b40c17c40395b402d
private def rw91 : Nat := stripes 119 12 0x1cb1451b6b971d2b3a1aeb21362b1e5ce1ef361e368059915ad5635b40a55d4049804037
private def rw92 : Nat := stripes 119 12 0x1ab1bb1b6c0f1b2bb11aeb99342b965ce1f0341f248458a35cd5625d40c08440355d402e
private def rw93 : Nat := stripes 119 13 0x1ab1bc196c871b2c2818ec11322c0e022ba95ee1783220128857b55cd5da5d40a65f4048884033
private def rw94 : Nat := stripes 119 12 0x18b232196cff192c9f18ec89302c862e217660e1008c56c75ed5d95f40bf8c40315f402f
private def rw95 : Nat := stripes 119 12 0x18b233176d77192d1616ed012e2cfe2e21ee60e1015cd6ca9055d95d419661404790402f
private def rw96 : Nat := stripes 119 13 0x16b2a9176def172d8d16ed792c2d76022d0f2c22dc60e10260d6509454eb6140be61403094402d
private def rw97 : Nat := stripes 119 12 0x16b2aa156e67172e0414edf12a2dee2a23ca62e08a60d6c89853fd6140a863404698402b
private def rw98 : Nat := stripes 119 12 0x14b320156edf152e7b14ee69282e662824b862e08b62d6c79c530f6340bd6340319c4029
private def rw99 : Nat := stripes 119 13 0x14b321136f57152ef212eee1262ede022e752625a664e01362d73fa052216340a9654045a04027
private def rw100 : Nat := stripes 119 12 0x12b397136fcf132f6912ef59242f5624269464e01464d73ea451336540bc654032a44025
private def rw101 : Nat := stripes 119 12 0x12b398117047132fe010efd1222fce22278266df9c64d7b6a850456540aa674044a84023
private def rw102 : Nat := stripes 119 13 0x10b40e1170bf11305710f049203046022fdb20287066df9d66d7b5ac4f576740bb674033ac4021
private def rw103 : Nat := stripes 119 12 0x10b40f0f71371130ce0ef0c11e30be1e295e68df2566d82db04e696740ab694043b0401f
private def rw104 : Nat := stripes 119 12 0xeb4850f71af0f31450ef1391c31361c2a4c68df2668d82cb44d7b6940ba694034b4401d
private def rw105 : Nat := stripes 119 13 0xeb4860d72270f31bc0cf1b11a31ae0231411a2b3a6adeae68d8a4b84c8d6940ac6b4042b8401b
private def rw106 : Nat := stripes 119 12 0xcb4fc0d729f0d32330cf229183226182c286adeaf6ad8a3bc4b9f6b40b96b4035bc4019
private def rw107 : Nat := stripes 119 12 0xcb4fd0b73170d32aa0af2a116329e162d166cde376ad91bc04ab16b40ad6d4041c04017
private def rw108 : Nat := stripes 119 13 0xab5730b738f0b33210af3191433160232a7142e046cde386cd91ac449c36d40b86d4036c44015
private def rw109 : Nat := stripes 119 12 0xab5740974070b339808f39112338e122ef26eddc06cd992c848d56d40ae6f4040c84013
private def rw110 : Nat := stripes 119 12 0x8b5ea09747f09340f08f409103406102fe06eddc16ed991cc47e76f40b76f4037cc4011
private def rw111 : Nat := stripes 119 13 0x2374d08b5eb0774f706f4810e347e04f40d0e30ce70dd496eda09d046f96f40af71403fd0400f
private def rw112 : Nat := stripes 119 12 0x6b66107756f0734fd06f4f90c34f60c31bc70dd4a70da08d4460b7140b6714038d4400d
private def rw113 : Nat := stripes 119 13 0x236d70436d60475ea0735740435710a356e0a32aa72dcd270da80d8451d7140b073403ed8400b
private def rw114 : Nat := stripes 119 12 0x2374d0636620535eb0835e606357308339872dcd372da7fdc442f7340b5734039dc4009
private def rw115 : Nat := stripes 119 11 0x4b6d905366204366106365e06348674dc5b72daf7e043417340b175403de04007
private def rw116 : Nat := stripes 119 9 0x436d90436d604357474dc5c74daf6e442537540b475403ae44005
private def rw117 : Nat := stripes 119 7 0x5b6d976dbe474db6ee841657540b277403ce84003
private def rw118 : Nat := stripes 119 6 0x74dbe574db6d7540b3ec407775403bec4001
private def rowsT (i : Nat) : Nat := (if i < 59 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then rw0 else (if i < 2 then rw1 else rw2)) else (if i < 5 then (if i < 4 then rw3 else rw4) else (if i < 6 then rw5 else rw6))) else (if i < 10 then (if i < 8 then rw7 else (if i < 9 then rw8 else rw9)) else (if i < 12 then (if i < 11 then rw10 else rw11) else (if i < 13 then rw12 else rw13)))) else (if i < 21 then (if i < 17 then (if i < 15 then rw14 else (if i < 16 then rw15 else rw16)) else (if i < 19 then (if i < 18 then rw17 else rw18) else (if i < 20 then rw19 else rw20))) else (if i < 25 then (if i < 23 then (if i < 22 then rw21 else rw22) else (if i < 24 then rw23 else rw24)) else (if i < 27 then (if i < 26 then rw25 else rw26) else (if i < 28 then rw27 else rw28))))) else (if i < 44 then (if i < 36 then (if i < 32 then (if i < 30 then rw29 else (if i < 31 then rw30 else rw31)) else (if i < 34 then (if i < 33 then rw32 else rw33) else (if i < 35 then rw34 else rw35))) else (if i < 40 then (if i < 38 then (if i < 37 then rw36 else rw37) else (if i < 39 then rw38 else rw39)) else (if i < 42 then (if i < 41 then rw40 else rw41) else (if i < 43 then rw42 else rw43)))) else (if i < 51 then (if i < 47 then (if i < 45 then rw44 else (if i < 46 then rw45 else rw46)) else (if i < 49 then (if i < 48 then rw47 else rw48) else (if i < 50 then rw49 else rw50))) else (if i < 55 then (if i < 53 then (if i < 52 then rw51 else rw52) else (if i < 54 then rw53 else rw54)) else (if i < 57 then (if i < 56 then rw55 else rw56) else (if i < 58 then rw57 else rw58)))))) else (if i < 89 then (if i < 74 then (if i < 66 then (if i < 62 then (if i < 60 then rw59 else (if i < 61 then rw60 else rw61)) else (if i < 64 then (if i < 63 then rw62 else rw63) else (if i < 65 then rw64 else rw65))) else (if i < 70 then (if i < 68 then (if i < 67 then rw66 else rw67) else (if i < 69 then rw68 else rw69)) else (if i < 72 then (if i < 71 then rw70 else rw71) else (if i < 73 then rw72 else rw73)))) else (if i < 81 then (if i < 77 then (if i < 75 then rw74 else (if i < 76 then rw75 else rw76)) else (if i < 79 then (if i < 78 then rw77 else rw78) else (if i < 80 then rw79 else rw80))) else (if i < 85 then (if i < 83 then (if i < 82 then rw81 else rw82) else (if i < 84 then rw83 else rw84)) else (if i < 87 then (if i < 86 then rw85 else rw86) else (if i < 88 then rw87 else rw88))))) else (if i < 104 then (if i < 96 then (if i < 92 then (if i < 90 then rw89 else (if i < 91 then rw90 else rw91)) else (if i < 94 then (if i < 93 then rw92 else rw93) else (if i < 95 then rw94 else rw95))) else (if i < 100 then (if i < 98 then (if i < 97 then rw96 else rw97) else (if i < 99 then rw98 else rw99)) else (if i < 102 then (if i < 101 then rw100 else rw101) else (if i < 103 then rw102 else rw103)))) else (if i < 111 then (if i < 107 then (if i < 105 then rw104 else (if i < 106 then rw105 else rw106)) else (if i < 109 then (if i < 108 then rw107 else rw108) else (if i < 110 then rw109 else rw110))) else (if i < 115 then (if i < 113 then (if i < 112 then rw111 else rw112) else (if i < 114 then rw113 else rw114)) else (if i < 117 then (if i < 116 then rw115 else rw116) else (if i < 118 then rw117 else rw118)))))))
private def board : Board := ⟨119, rowsT, 0x800000000000000000000000000002200000000000000000000000000000080000000000000000000000000000020000000000000000000000000008008000000000000000000000000000002000000000000000000000000000000800000000000000000000000020000200000000000000000000000000000080000000000000000000000000000020000000000000000000000080000008000000000000000000000000000002000000000000000000000000000000800000000000000000000200000000200000000000000000000000000000080000000000000000000000000000020000000000000000000800000000008000000000000000000000000000002000000000000000000000000000000800000000000000002000000000000200000000000000000000000000000080000000000000000000000000000020000000000000008000000000000008000000000000000000000000000002000000000000000000000000000000800000000000020000000000000000200000000000000000000000000000080000000000000000000000000000020000000000080000000000000000008000000000000000000000000000002000000000000000000000000000000800000000200000000000000000000200000000000000000000000000000080000000000000000000000000000020000000800000000000000000000008000000000000000000000000000002000000000000000000000000000000800002000000000000000000000000200000000000000000000000000000080000000000000000000000000000020008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000⟩

private structure Trial where
  x : Nat
  blue : Nat
  pos : Nat

private def trialCheck (s : Board) (get : Nat → Nat) (v0 : Nat) (t : Trial) :=
  walk s (fun p => get p >>> 12) 120 (v0 ||| s.initial ||| row s t.x)
    (t.blue ||| cell s (v0 ||| s.initial) t.x) t.pos != 0

private theorem trial_sound {n c get s v0} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    (hrow : ∀ x < s.width, checkedRow n s x = true) (hinit : checkedInitial n s = true)
    (valid : ∀ p, validMove n (get p) = true) (hv0 : Compatible s c v0) {t : Trial}
    (h : trialCheck s get v0 t = true) (hb : Blue c t.blue) : c t.x = false := by
  cases hx : c t.x with
  | false => rfl
  | true =>
    have ht := @row_compatible n s c (geometry_ok hs hw) hrow
    have init := initial_compatible (geometry_ok hs hw) hinit
    have base := compatOr hv0 init
    have he := walk_ok (fun x => @ht x) (fun p => validMove_hit hs hw (valid p))
      120 (v0 ||| s.initial ||| row s t.x) _ t.pos (compatOr base (ht hx)) (blueOr hb (base t.x hx))
    simp [trialCheck,he] at h

private def accumulate (b : Nat) (t : Trial) :=
  if (t.blue &&& b) == t.blue then Nat.lor b (1 <<< t.x) else b

private theorem by_trials {n} (s : Board) (get : Nat → Nat) {k : Nat} (trial : Fin k → Trial)
    (hrow : ∀ x < s.width, checkedRow n s x = true) (hinit : checkedInitial n s = true)
    (valid : ∀ p, validMove n (get p) = true) (v0 b0 : Nat)
    (hchecks : ∀ i, trialCheck s get v0 (trial i) = true) (finalMove : Nat)
    (hvalid : validMove n finalMove = true)
    (hfinal : ((finalMove >>> 12) &&& ((List.finRange k).map trial).foldl accumulate b0) =
      finalMove >>> 12) (c : Nat → Bool) (hs : ∀ x < n, c (n-1-x) = c x)
    (seed : ¬ Wins n c → Compatible s c v0 ∧ Blue c b0) : Wins n c := by
  by_contra hw
  obtain ⟨hv0, hb0⟩ := seed hw
  have hb : Blue c (((List.finRange k).map trial).foldl accumulate b0) := by
    apply List.foldlRecOn (motive := Blue c)
    · exact hb0
    · intro b hb t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      unfold accumulate
      split
      · rename_i he
        exact blueOr hb (blueSingle (trial_sound hs hw hrow hinit valid hv0 (hchecks i)
          (blue_sub (beq_iff_eq.mp he) hb)))
      · exact hb
  obtain ⟨i,hi,hc⟩ := validMove_hit hs hw hvalid
  have hh := blue_sub hfinal hb i hi
  simp_all


private def movesPage0 : Nat := 0x1555555540000042a0000000000000001fffe000000000049e0c183060c102040810000000000003988000000004924924924920000000003255294a5210842100000000000000000a8624090240902408020080200802000283c4812048120481204810040000000051180000001249249249248000000000032b000000000000000000001fffe00000228000000000000007fff8000000000004b4000000012492492492480000000001940000007fff8000000000000000000014f0000001fffe0000000000000000000299060c18306040810204000000000001cc000000000000000003fffc00000000091800000000000000000ffff00000000120000000000000492492492492000000630000000000124924924924800000000c8400000000008421084210842108421280800000000000000000924924924924302000000000000000000ffff0000000023e0000000002aaaaaaa80000000000008c400000000000002aaaaaaa8000000011000000000000000000000003fffc00010e0000000000007fff8000000000000026c0000000000000000000ffff000000046800000000000000000000000007fff880000000000000000000003fffc00000116800c006003001800c0060010008005a02824120900804020100804020100802426666662222200000000000000000002270000000000000011111111111111114005294a5290842000000000000000000a90a528421084210842000000000000014de66666622200000000000000000000229081020408102040000000000000000742000000000000000003fffc000000002420000000000000000007fff800000004740000000000924924924924000000018fa9421084210842108400000000000053201111111111111111000000000000086630303030202020202020202000000206c0000000000000000000003fffc0000878000002aaaaaaa800000000000000023f000000000010842108421084210842a0092482082082082082082000000000189e0c08102040810204081020408000038a00000000000aaaaaaaa0000000000022d000000000000007fff80000000000025c000000000000000000001fffe0000044c00000000000000000001555555540103a94a52842108420000000000000000541000000000000000000000aaaaaaaa0408000000000000000000000155555554800000000000000000000001fffe000008900000000000003fffc000000000000132008421084210842108421000000000a46000009249249249240000000000000cd082104208410820040080100200400d804cccc888888800000000000000000044b18181818181010101010100000000104733333331000000000000000000000115a66662222222000000000000000000225249249000000000000000000000000360
private def movesPage1 : Nat := 0x11111111111111110000000000085600002222222222222222000000000109c0009249249249240000000000000019da04812048120481204802000000000a25000049249249249200000000000000670000000492492492492000000000000cbd4a52108421084210000000000000029c80000000000000015555555400000021a0000000000000003fffc0000000000252001249249249248000000000000000cf400000000000000000000007fff80008600000000000000124924924924800030f00000555555550000000000000000048681204812048120480200802000000286c00000000000000000000001fffe00085000000000000000009249249249240306000000000000000aaaaaaaa0000000438000000092492492492400000000000cb14a52908421084200000000000000029f00000000000000000000001fffe00010d0000000000000004924924924920006180000000000055555555000000000008a8000000000000001fffe00000000000954183060c102040810204000000000072a000000000000000000003fffc0000022a000049249249249200000000000000cdc000000000000ffff000000000000009a80000210842108421084210840000051618181818181808080808000000000105444221108844020100804020100000245a0c183060c1830200000000000000039f00000002222222222222222000000041d0000000000049249249249200000006380000000000155555554000000000008b000000000000ffff0000000000000009ca94a5084210842100000000000000053c0000000000000000aaaaaaaa00000043000000000000000003fffc0000000004900000001555555540000000000000011d80000000000000000000aaaaaaaa0020900000000000000000000155555554040a0000000000000000000002aaaaaaa88040000000000000000000ffff00000008c8000000000000000000000007fff80107521084210842108421000000000000a5e012492492492480000000000000000d044081020408102040000000000000039dcccccc88888000000000000000000044f81818181810101010101010000000103e000001249249249248000000000000cc60606060404040404040404040000040bc1830408102040810204081000000071c00155555554000000000000000000049b060c18204081020408102000000001c8c00000000000007fff8000000000000980000000000000000000000ffff000011000005555555500000000000000000048f060810204081020408102040800001c566444444444444400000000000000021f80000000009249249249240000000032200000000000000003fffc00000000024a102040810204081020408102040801c260c183060c1810204000000000000039b8000000000000000aaaaaaaa000000219
private def movesPage2 : Nat := 0x5555555500000000000045e00000000000000000001fffe00000045c000000108421084210842108420002870c0c0404040404040404040404040080a99988888888880000000000000000088c000000000000000055555555000000858000000000000000000000007fff8008400000000000000003fffc000000000126000000000aaaaaaaa00000000000004680000000001fffe00000000000000004fd4a5294a10842000000000000000002a30000000007fff8000000000000000014300000000000001249249249248000062400000000ffff00000000000000000051a0c183060c1830400000000000000039fa8421084210842108420000000000052d00111111111111111100000000000085e240902409024090240100400000002880606060606060404040400000000004158c0c0c0c0c0c0c08080000000000008330000000000000000000003fffc00002220000000000000000000000003fffc0410000000000000003fffc000000000009580000000003fffc00000000000000013e830604081020408102040810000000e36000000000000000004924924924920c0c0000042108421084210842108000028a000000000003fffc0000000000000013a0000012492492492480000000000006640008888888888888888000000000010b40000011111111111111110000000021080000000001fffe00000000000000013d00124924924924800000000000000067c000000000001fffe000000000000004dc4210842108421084210800000000029400000000000000000000000003fffc10283060c183060810200000000000000e700042108421084210842108000000014840008421084210842108421000000028e800000000000002492492492490000310102040810204081020408100000000e3e9249208208208208208000000000018b60c183060408102040810000000000394c0c0c080808080808080808080800080f000000000111111111111111100000826000000000000005555555500000000878884422110884422100800000000004960000000000000000000000003fffc0106000000000108421084210842108420a08000000842108421084210842100001448000000000000000002aaaaaaa80001080000002492492492490000000000003300000000007fff8000000000000000028503030303030202020202000000000209c0000000000002492492492490000018a800000000000002222222222222222401000000000000000000924924924924602000000000aaaaaaaa00000000000008cc0000000000000000000015555555410180000001084210842108421084200050d000000000000000000000003fffc0021200000000000002222222222222222100c0000000155555554000000000000011bc0c0c0c0c0c0c0c080000000000000837
private def movesPage3 : Nat := 0x55555555000041ea521084210842108400000000000014d00000002492492492490000000000019680011111111111111110000000000042c0000ffff00000000000000000000002af2222222222222220000000000000010ec00003fffc000000000000000000000a98000000000000000000001555555542020000000000000088888888888888888040000000084210842108421084210014292410410410410410410410000000031080009249249249240000000000000033a000000000000000007fff80000000024400000000000000000003fffc0000004600000000444444444444444400000020d80000015555555400000000000000023e00000001fffe000000000000000000290000000000003fffc000000000000004e000000000000000000aaaaaaaa0000109000000000000000049249249249200309421084210842108421080000000000a540000555555550000000000000000009182222222222222222000000000000021b0000000000000000ffff0000000000128221108844221008040201008000001234003fffc000000000000000000000005714a5294a52800000000000000000002a84ccccccc80000000000000000000004570000000000aaaaaaaa0000000000004600421084210842108421080000000014940000000555555550000000000000011c800000000007fff80000000000000013b000000222222222222222200000000841000c003000c003000c003000c00103818842108421080000000000000000002a604020100804020100800000000000093398888888888888800000000000000087c000000000000aaaaaaaa000000000089c000000000000007fff8000000000009600000000000492492492492000000031d000000842108421084210842100000a2600000000444444444444444400000106000011111111111111110000000000214ccc444444444440000000000000000442000000003fffc0000000000000000028a000000249249249249000000000000cb8000000000000000001fffe000000008f20408102040810204081020408100070c210842108400000000000000000000aa355555554000000000000000000000096000000003fffc000000000000000000a3800000000000aaaaaaaa0000000000229000000000000000249249249249000616000aaaaaaaa000000000000000000092c0000001fffe0000000000000000000a500000000924924924924000000000032a81818181818181808000000000000106ca5294a5290800000000000000000015366644444444444000000000000000022180000aaaaaaaa00000000000000000245000000000000000001555555540000422000000000000000000924924924924c000000000000002aaaaaaa80000000011200000000000000000000000001fffe101
private def movesPage4 : Nat := 0x2aaaaaaa80041481204812048120481004010000000287800000000000055555555000000000112800000000000000aaaaaaaa000000021d00000002aaaaaaa800000000000000474220440881102204008010020040082c14000001fffe00000000000000000000a70000000000000222222222222222204050000000000000000000000000ffff0206220440881102204408801002000002c5c8210420841082104208010020000058b0000000000000000000ffff000000011c010410410410410410410410400000c2a00000000000011111111111111110101a01806018060180200802008020000509140810204081020408102040810000710888888888888888800000000000000875020408102040810204081020408001c34c30c30c308208200000000000000031f142850a1428508100000000000000073c0000000000000000002aaaaaaa800041c0000208208208208208208208208018240000000000000555555550000000011080000000000000000002aaaaaaa80020b80601806018060180601000000000144f0303030303030101010000000000020b8a142850a14081020400000000000039980000000000888888888888888800040f000000000210842108421084210840a0a0000000000000000001fffe000000046cc30c304104104104100000000000031880000000000001fffe000000000000131000000000000024924924924900000626000000000000000aaaaaaaa000000086ca1428408102040810204080000000390000000000000007fff80000000000012f30c308208208208208200000000000c5800000000000022222222222222220101c0000000000000000002aaaaaaa800106000000000000002aaaaaaa8000000021f000000000005555555500000000000456000000000000000009249249249240c100042108421084210842108000000029000040810204081020408102040810270100000000000000000000000ffff00021650a142850a10204080000000000001cd4a142810204081020408102000000038f142040810204081020408102040000712004444444444444444000000000000862002040810204081020408102040811c080000010410410410410410410410430180000000000002aaaaaaa80000000022381818181808080808080808000000103c0000001fffe000000000000000000052c000000008421084210842108421002849861041041041041041040000000006260000000000000000492492492492006106186082082082082082000000000018ac00000000000000000000aaaaaaaa0103084084084084084084080080080080c0730c30c208208208208000000000000c640001111111111111111000000000010a80002aaaaaaa8000000000000000001240000001fffe000000000000000000014d
private def movesPage5 : Nat := 0x9249249249240000000000000067200055555555000000000000000000092804000800100020004000800100020783000000000ffff000000000000000001442850a142850a040800000000000000e7450a142840810204081020000000001c9c0000000055555555000000000000011a8000000001111111111111111000004142850a1408102040810204000000000e4a6182082082082082082080000000018940104104104104104104104104000030980000000000000002aaaaaaa8000002170000000000492492492492000000006400000421084210842108421080000014640000000007fff80000000000000000a0000000041041041041041041041041600000104104104104104104104104000c1a0000000111111111111111100000010680000000002108421084210842108428180249249249249000000000000000034081808080808080808080808080808100c0055555555000000000000000000009380000000000000000155555554000010980000000002108421084210842108450280601806018020080200802008020141100600c018030060080100200400802c24000000410410410410410410410413008421084210842108421080000000005270003fffc00000000000000000000002b300600c018030060040080100200402c20000000000000000000000000ffff0082902102102102102102100100100100c080001fffe00000000000000000000002b100c0300c0300c0300c01000000000289800000000000000000002aaaaaaa8010400000001fffe00000000000000000014900000000000000000015555555400041a00000000000055555555000000000089860606060602020202020200000000411000000000000492492492492000000319308208208208208208208200000000c400000000000444444444444444400010420180601806010040100401004010050480000000000001555555540000000022200000000001249249249248000000063c000000000000002492492492490000c38000000000ffff00000000000000000a0800000000222222222222222200000415000000000000444444444444444400812000000000492492492492000000000c8cc30c30c304104100000000000000031e80000000000055555555000000000022841209048241008040201008040000122a41041041041041041041041000000186844088110220440881102200000000591200900480240120090048024010000d100088888888888888880000000000008640000000005555555500000000000008c80000000000004924924924920000018b00000000000124924924924800000031b000000000842108421084210842100a0e0000000155555554000000000000008e00000002aaaaaaa80000000000000011e000000001555555540000000000000236
private def movesPage6 : Nat := 0x1818181808080808080808080000010342409024090240902409000000000028a808004002001000800400200100080684000000004924924924920000000000329004210842108421084210800000000a44000810204081020408102040810205c000000000092492492492400000000019380000000000007fff8000000000000133000084210842108421084210000000a3630202020202020202020202020202200c4812048120481200802008020000050b090240902408020080200802008020a050000000004924924924920000000006480000000001111111111111111000010480000000022222222222222220000020b00000000000092492492492400000031a000000000000222222222222222200810000002aaaaaaa80000000000000000906030180c060300804020100800000048e294a5294a10800000000000000000054b120481204812048100401004000001432040810204081020408102040810201c1c0000000000009249249249240000018b80000000000000492492492492000031100000011111111111111110000000083f1084210842108421084000000000014b00800400200100080040020010000068a80000000000000000555555550000021400000000000004924924924920000062900c0300c0300c0300401004000000287060606060606060202000000000000419406030180c0603010080400000000092683060c081020408102040800000000e4482412080402010080402010080402240ca142850a04081020408000000000039641020408102040810204081020400070e4924924000000000000000000000006ba50a142850810204081000000000001cb80000210842108421084210840000028ba0820820820820820820820800000061b00000000444444444444444400000083250a142850a14280000000000000001d040000492492492492000000000000019b002aaaaaaa8000000000000000000024f000000000000888888888888888800814000000002492492492490000000000c980555555550000000000000000000012880024924924924900000000000000033c0007fff800000000000000000000002b40000444444444444444400000000010a102409024090240100401004010000508c06030180c0602010080402000000091d000007fff8000000000000000000002a4100804020100804020100800000002484003fffc00000000000000000000000ad8000aaaaaaaa00000000000000000024930c30c30c308200000000000000000c890303030101010101010101010000020580000ffff0000000000000000000000aa80000000000ffff00000000000000013c101020204040808101020204040809e04000000000000001249249249248000c340000000000088888888888888880020640c0c0c0c0c0404040404000000000826
private def movesPage7 : Nat := 0x4242424242424202020000000000010604422110884422110080400000000024a00888888888888888800000000000021a202404809012024040080100200400b0a102040810204081020000000000000e682222222222222222000000000000010dc0004210842108421084210800000028e59249249249000000000000000000034c020820820820820820820820800000c2c30303020202020202020202020000204d090908080808080808080808080004080810204081020408102040000000007261204812048020080200802008020094048484848484848080808000000000020b500900900900900900900100100100604a1212121010101010101010100000081800249249249249000000000000000067e0044444444444444440000000000010c10909090901010101010101000000040ea12121212120202020202000000000825000002aaaaaaa80000000000000000485041041041041041041041040000001872003001800c006003001800c004000687c00c00c00c00c00c00c00800800800c0b104082041020810408204102080001a24000000000000000249249249249000c29090909090908080808080000000004142121212020202020202020202000008154202020202020202020202020202030004210842108421084000000000000014e10909090909090908000000000000041c00044444444444444440000000000042e00000888888888888888800000000084c0000041041041041041041041041018180000000000044444444444444440020580000000088888888888888880000041780c0603018040201008040201000012264210842108421000000000000000015080000000000007fff800000000000009a00003fffc00000000000000000000015680601806018060100401004010000142600001555555540000000000000000091000007fff8000000000000000000000aa0c0c0808080808080808080808080080b210842108421000000000000000000a8e015555555400000000000000000000940000007fff800000000000000000000a8000000000000011111111111111110404000002222222222222222000000000848c444444444444440000000000000010f3eaaaaa8000000000000000000000012e24104104104104104104104000000061e000000820820820820820820820820c084444444444444444000000000000010e00000002222222222222222000000020f155555554000000000000000000000256000000aaaaaaaa000000000000000048092410410410410410410400000000189020100804020100804020000000000495000000000000000012492492492480307000000008421084210842108421000a16809012024048090120200400800002c5400000444444444444444400000000211a02404809012024048090100000000b20
private def movesPage8 : Nat := 0x210842108421084000000000000000a7a0000002aaaaaaa80000000000000008f40000004210842108421084210800028800410410410410410410410410000061440902409020080200802008020080340103020202020202020202020202020201c02040810204081020408102040810382c0300c0300c0300c02008020000000a1d800c006003001800c0060020010009a0430303010101010101010101010000204882104208410821002004008010020583104208410821042084108200000000b21208410821042084100200400801001616410821042084108210020040080002c44000000001084210842108421084202830500a0140280500a01002004008000b0f30c30c304104104100000000000000c6e008102040810204081020408102041c100408102040810204081020408102038340603008040201008040201008040290122110884422110804020100000000124607fff800000000000000000000000058488442211080402010080402010000488c0180300600c018030040080100000b14000001041041041041041041041040c0a00082082082082082082082082000183c092492492492400000000000000001a190204081020408102040810204080070b304104104104104104104100000000c3e40840840840840840800800800800b004a140810204081020408102040000038b800001084210842108421084200000515202101080840420210108080040021a0800000888888888888888800000000109400000000000000002492492492490182841041041041041041041041000000618400900240090024009002400900201c10208104082041020810408200100083414002aaaaaaa8000000000000000000126082041020810408204102081000800d0b00000924924924924000000000000066a00000042108421084210842108000144400ffff000000000000000000000000ae808421084210842108421000000000524000042108421084210842108000000a3440210084021008402100840210004381109090909080808080808080000000410102102102102102102102100100000c149249249249240000000000000000006924422110884422110880000000000024c46020202020202020202020202020240121212020202020202020202020200080d001041041041041041041041040000c220000000000088888888888888880010340000000000aaaaaaaa00000000000117000000000022222222222222220000411181818181818181800000000000001074249249249249000000000000000000d1904824120904824020100800000000492110884420100804020100804020100908000010842108421084210842000000a30000007fff80000000000000000000054504824020100804020100804020100c80000000444444444444444400000000422
private def movesPage9 : Nat := 0x88044022011008804402200100081a0c8241209048040201008040201000024488844221108844020100804000000048f81555555540000000000000000000025208040201008040201008040201000121e1555555540000000000000000000009500000092492492492400000000000019980102040810204081020408102040870340240240240240240200200200200380000000010842108421084210842000143d249249200000000000000000000001ad044022011008804402201100800400d0a000421084210842108421080000000a3c4210842108421084210800000000014a50909090909090901000000000000041a80000001111111111111111000000041c000820820820820820820820820000c2080480480480480480480480080000305440810204081020408100000000000396c0c0c0c0c0c0c0808080000000000082f412090482412090482000000000001260000000000011111111111111110001038280500a0140280400801002004008582200480120048012004801200480020e0541209048241209040201000000000124e82412090482402010080402000000246e030180c0402010080402010080400485888110220440880100200400801002b01082010402080410082010402080411e068120481204812040100401004000028510240902409004010040100401004050380004104104104104104104104100060c002082082082082082082082080000c2400ffff00000000000000000000000057a001800600180060018006001800407038500a0140280500200400801002004b0280c06030180c06030080000000000125c80240120090048024012001000800740100480240120090048024010008004681a00240048009001200240048009001f0080c0602010080402010080402010092049249041041041041041000000000018a888442201008040201008040201008482084084084084084084004004004004c020a0140280500a0140280400800000163450a102040810204081020408000001c64c30c30c30c104000000000000000032188208208208208208208208200000061980c06030180c06030100000000000125e00008208208208208208208208200182c20100804020100804020100804020483042010804201080420108042010800e0b00ffff0000000000000000000000002be00000041041041041041041041041180902409024090240902408000000000514088110220440881100200400801000b0ceaaaaaa800000000000000000000004b46186186104104104000000000000018e2030180c06030180402010000000004929861861861860000000000000000006499999999110000000000000000000008a6000000002108421084210842108401420808404202101080840420210008006864ccc88888888800000000000000000447
private def movesPage10 : Nat := 0x208410821042084108210020000001638024924924924900000000000000000d0807fff8000000000000000000000000b024924924924900000000000000000034880300600c01803006004008010000162680480480480480480480480400000306024024024024024024024004004000607c006003001800c0060030018004000d0e000842108421084210842100000000a3e809012024048090120040080100002c4a06060202020202020202020202000407044022011008804402201100880000d13492492492490000000000000000000696210210210210210210210210000003069024090240902008020080200802005050500a0140280500a00400801002000b0d20420420420420420420400400400181a84840404040404040404040404040202100900900900900900900800800800606202404809012024048090020000000b1d41209048241208040201008000000123c000000021084210842108421084001430249249249249000000000000000001a2884084084084084084084080080000c1309009009009009009008008008008180c140280500a01402805002004000002c60481204812048020080200802008005060500a0140280500a01402800000000b23102040810204081020408102000000e30204081020408102040810204081001c282010080402010080402010080000048c406030180c0402010080402010000091480c0603008040201008040201008012148480808080808080808080808080820144204204204204204204200200200060700000410410410410410410410410060849249249248000000000000000000069c924924924800000000000000000000d45249249248000000000000000000001aa202404809012024008010020040080b0780300600c0180300600c010000000163f00600c0180300600c0180100000002c7880420108042010804201080420100704c00c00c00c00c00c00c00400400400c0a22110884402010080402010080400121a12012012012012012002002002002300c00082082082082082082082082000307018006001800600180060018004001e00
private def movesPage (i : Nat) : Nat := (if i < 5 then (if i < 2 then (if i < 1 then movesPage0 else movesPage1) else (if i < 3 then movesPage2 else (if i < 4 then movesPage3 else movesPage4))) else (if i < 8 then (if i < 6 then movesPage5 else (if i < 7 then movesPage6 else movesPage7)) else (if i < 9 then movesPage8 else (if i < 10 then movesPage9 else movesPage10))))
private def moves (i : Nat) : Nat := ((movesPage (i/64)) >>> (131*(i%64))) % (1 <<< 131)

private def digitsPage0 : Nat := 0x3d4f40f4162c8a01b4ad1e4f3300f2184f10f4dd1e4013a83f168f03bc6d02898120da280ee39879398562f8253b4ec330a03ace63a479190ea398e93a03e014e7398e52d4e40b01a220250809e38ca41d85c2ecdc1e4e2288e13809203475068a9154df0c8592d08e37879144dd17018244dc36cda0548303457364d82c8761705c35cd60605e288d51d8d434cb40782c158b91546c2a4d2128591e0d1154692e8b434094078cf070ce3348b1b083330a932c941301c31cc6328c4324ab054c81181c31cc6314c419c811444130c582482e1e4a2308c10900a3003e1a42e0cc512fc852f8bd2f0a21481f2ecba2a8b9154b8018b72d8b22d49b2c4060d4b4018920e0b32c8b12c09d198792bc2011c062b8952b4ac0b0572ac562a8a90c45e2a05129c3216c09298a5238102900228c322544a288a1040a01280227c9e1949d05c1b27083068190201726c9526899208982485925c96254592047b25051008930c8860a4920206e2444b1481e03c3e118501141c0a0902045a23c8e078880ac832348c22c51228520082d080892208721857214840308315082204021484b2007f1f8061f44b1ec7a0d07c1ec7a1e47816c771d834018341d409018681d0731c8511c4701bc6e1646d058321b06b1a8690d06819c09198651903418c62184601603e17c5e1745c16c560545a164580741e15c56154540a01814c38074521445013c4e1341c1304b0cc4a1241b038480cc47118451004410c420cc411003f0f8330f4060f03b0e839084380dc360d4340cc32020310c02f0b82d0942c0a0290ac260a8290940f0a00a02827098250900c08c220842007c1e0741c06c1a0641805c160241505013048110400f0380d0300602c0a0240801c060140400c0200400
private def digitsPage1 : Nat := 0x560b8368f040d0346c4903c8b2384427d2f1f4b341c6c2e05a55cf04bd1627087558a11b1514c55522ced009540ac5a54c8b49c9f27c7d3043116d521b80251c0a1201b4d09c22d515355053d4e3c07d5048b5351b2b0634842e5114c195003254b5051e100261dd444454a40d085243332433325484d4d12e45509c743246e0052d36d1e470361008c190450dc712e06b309475180434426514c25109e0985d1504050cfd4bd424b5414ec7a32c8315c26500654d9184d13f38d3a0153e3153d4f05a1f47a4ed3a4b4344e4214e049320890dd370a05d3f42e08449470214d8253080a2ad0a01c5d320a919caa1c4b80845d2e02619c212585d4d49821c2b4d0ff429201742e2003440100428691dc672a825028c3359334c9310846c1c41b4c021084960104548843024db46c5003c3610128325221d03e2602846074368b83252f4b9034b52c0d10011c860a8b40289c3fc080c4d12d0ed4ac09354864640a36849120864a821149112182a1485a3cc12080ff0a0250991a1112722129428710950a0d4f52286b4a0252ecf10d5272d1264940a30124481234786e33401365220c4b448518028482d0d1480b3298c23e11f4785a2d11d2d0281dce82cc150282047069334020f80146d0427c060391a45c7046513024254601b0cc8a074f8028be0b008454cc0cc540941945c4b0203431c7a4587733115450212ec9f3080a0a11312c8d1681940c9f401123b40a3bcab020a50d511198260191043c030d10e434b33d4c90c41a3bc212ec9641c080b10c2ed0b428480a1092ed083dd071d036418f70d498414b82ccb04100140c503141c000c3160272f848408b31f501400ff15867068b03f8fc3f4fb2ac6c094ed1a89e3acfc3ecfa3e4f82400a3dcf6
private def digitsPage2 : Nat := 0x1748d4611e2a49e0c403015a25c4a80d43c45c9e5c49e1946354d341200a3685d685a0480366801f1d1180953c38d9f51c796756b3f8c26799d4e80c0d8b81a04667018124954bc051b4f00a1134ed083086d031774c4791452566cb62a18f668ba5746706cf43e93e6647115c5b661973859563c26024251511e3c17c6558f659913cc1b194fd3d1953218f315944700f2d0e4624831501b64d8e274b66459156cab2147564870178fc6459063c0410c2b1258e62c2b1558b6349d3158b4f85d3b8765053f0288306c871758c2756c62cdc3805d504263c8b92a85d50066010db6298933d885704761c6727056055256194d4b41c615842786a4b0ea238c2415613452256049195423042519c56168092052535424300251584923d0360c7d4bcba609812289e601035a89e09c9e09d2f278275fd7e5f408241610691e3f08a5e4bf2d08a448b43682547d785f0b43547d2d11b2288a0844d588772e1372d17b5e830270c25e4b4598212ed1458886098ab095615e0d51492028c7a555220996147cbf181774508a4496a0715f50568471515d8880dcc02f9741d8695d55150174300ff10d5103c025c4d15cd725c00a02571175464b5055840a120b35c16340c7d588db1a87836477510a81d95f158be055565bcb62116d1156e32c5b2f87730168470042116d115215b0215a93f480275195f5ac8d584152a43827c9a08518415614815e591555a969039383dc49484852f8560e161124175a11e11566445674611e1dd215995e168d12cc7d58c2527d6559163588871bc5509561488bb05c2a5808a31d5f070cf01045168f32815e0480a3695d2e0481693b57012010452409c1d55b10c6e480f018d59568ba2915145c093308b564db46c35308560a0b3
private def digitsPage3 : Nat := 0x7151c0d8ee338f13388d24c383388362cf24fd203800a368374dc5a62c090e0ce1e4bb44d6138ce81758b351c52d4cf0b483308254d04a294df3d539018d44e4ef42090300100c5392947909c963ddc40b0904ad341059f6a5a84f025159c367c0e02889208873a5b81585d708272c49c664e85c1ba389a625896034134085d704c82700d451706e915138d4051172082c5848d344b80d5c014da56c5b21a9203c13b5187d590e215025259021f59f3247a6986540882104950d0f0509b109dbf2f0346f8511284c351006c1524f0d92314b4c50f288385c020309172a5a6180540e0d4215a605131198c23305651c14630540942e4f16919866351a6259bd14c0b029373c8481942e2ccd12991919c9e4bceb3880a1d5524a5740c4c95914216934094546f140530c90f9bb0d0681e50a604c12e1ba4bc6d0716d299130fd456e5b83bdb7388705a0f34704c170123504717177660083c9b6204b20f03a0302d120c12e0572c8ee6d5ab19cab28cb25f05c5dcbb5f0b40804824c08204b20d5b42d03b3f80c5dc1c04c256cd733610c4708c09cd91dc18138b42d8a5608486c8d23f43a6b9a06c482465b01993c475ac1e48f0b00a5510f230c4128962341544daf69c142548d44ce82e096199ae6811809436278540c53c2c079584aa2e1a71b479254353681903dae078510ec6d6a42519cab218ff019672d082218281c5811ad4e6b531061ac579162e8aa19d736982d28028585172783c4bc6a3cc36351a239415240a82a4653c1ab2a4772a13d0ec0c098f23b8706a86b1c151031a96a02521d0c159201759f1952051d146a013158950b1a769879175a52e0be054a92fd671e5a509d1c05513690b66819f364b8309a35c4664dc2503c83194da05513
private def digitsPage4 : Nat := 0x19f324025248361cc34669f27b5ce6596a405eb7ac184f5eb101280f8b55f1274a43e478b522ca07c94f2203e330a25f1967c5a57c1013c11e5d122414905843e031ee7bda41503050c0c7b9ed755251252220c362d4f76d8b53dc253fd225a1ca7b1d14057b78c1f068c0095aa198b572901761851dcd3759d134c7b3bd7c659bd4941c7adc7755677a9510641a2983e474d57a42003892540a60f8d3199e822c0a0c0285440f304d3028e81699a3a9e72d46b3080a73d7c43c79404ef34c3b34cb42d4fb071e6150433c848028403c427401ce4b0852701a03843159d934c7b031e573cdf5050a170311c44855008335e478c1f2d46d735131c5813309e2d9e2098285752003c193a9e1728c20dc256f02e5f17b421014b1cd780984f120364a077c88308e04dda618dde7605a4d02844c4e2a18c695710d8a862d64451dc2fda63482d21c5603913774cc2a46914c2d095dc2f866224bf76d6b14dcd350dd731703f9a67258b3c1da1ec7a3257b5adda3f9cd7652062d6b3750123d6d094fc1bcd80e0dd364240a0a3125d4375552608702522191d827d9d3dd54094ed028bf2a5994455575cdd40487094c25a5850f97c5ed0840501759d5658142f9794a0b43357b039130958b0b0994e9d43f9d37341c1a4092e0a8288db01dd2745d14e52c559d01d14c610086cc5a1d41b4ec7b6f81c2e49073cfd3253b7397b278275f008471a0158251c4d96cc2d4a14e5c9ca734da430657045144079138703609e470ce1e51d730904d08f095cb38d0f04479144ce361a8728ce2d41f371c96c5462a05d721c7308f24dc674acb83c520369c52e05a62d92504513b4253cc372ac9c1749e3698b07c797143f028370551c03c4e339a84d0ce38c0a195b271811
private def digitsPage5 : Nat := 0x3cca80519014cfb17858155343eca814ca43b9636ee03178fa3ec6158cfb3080a2e490415541758b080f21212b690a53ed05028712dc1a764357646c20c443ec571586c174192dc87158253b45d765fa1f5d92f809291d839cfb0249c0958b175d9711053ecbe7e946826076fda533cdc1202870e080ae0075d552b60711d7b06855330a87f0b8169d62b59a6595f1601a2ac83214da5e57a504f415979368656119a57d7a4755f35460138b42e8ed0941a308190f8b43555f400d90cd5f5e91d57d880713c2409c4d00d3ad024716a5f9000b8ba6a4e0451bf8197e56c561d437178292a5eb669e05e97e5657b21c0a3453409e050511f308ed3c9192ac2720486204bf2d8fd2a0c845d0c3f40a4d008586046d91d45ce03e4f96e4570b0284a4361e925695b90b1290a00e3642e6f0f90f82b0fc870a42c1515d020f980d775f4af8095b034ab530b62316a09cd9168c95a81c04d057815054ce30445327cbe090cc649ee1e8f22f8a93a19a805531ad3d4707d5a90138c254ad22470741bcef34c252d05a4b1f2782002d17d7fd015ecba234243dc380bc361d9ee361521dcbf7b8fc0f04e115ff071682a8f756c0f110707613a704f15b162070f20dc273b4bf7f505024824792003c7f3e42c09d5f3cc0b0bcf6041bd57c2d2a80a30826460d95c95f589ce09d203e4553c87859dfe57c7d0b0b33091e098a30d8311ec2a46120591727f5550d8434601778cf30685f7f5624311e3dc0a038283fc13209fc78df657dfb2092b094262f8a945de057dfa2bc5d0d91726087480407e5df2bcda094be024772e05d7618b7e16a33d9b73c8b2d9e57c0142881b0c069795961457906c9e1457b67522098a07ddf67d58b1e9f4754430d1ce44434755e40d036
private def digitsPage6 : Nat := 0x7f2225dcb20ea211a6212bc237f9ef4a4a0094be0c0d3821b52f8ab094902c9521d55b2143a8821f2b5bf5e0202ad148785d6cc100f0702ac690c4a50402e2241034c0a30cd30d9b4810c30c4d9221b434e1b2d8405d0f2094b20d9bf5dce80c4be34c16684b66944306da56900b4d1502fe1d0b1a402d34091975d5a62d8a03801019c0e094102d93f1b165871fe290f20d9f6494235dcc32a84810ca93c07710c253c1502461b3c19238cf0504a06f606381a6268fc6959a475a53fc1556c2b5f0e0869eb5057f780dc75577444af051a18647d38cb2699a53c0e80f803281a6860b2739435a00d2406906daa728f07452b2a86c4787709c7b1ec6e00df5729d15a96a36a17738bf041d12a8c08586005034739d10cd8a759d17c89c094ed0aca9759d11586c094f74f03e0e1d6745ff0d0b43a0cc2d0cc7fd254b01c854e03b87f7621484e126502d82928568ee27d94114cf74d916245e5304758dd8405746e024124ea774b92a8134093d455bf5f90038d228251c5a1596fdbd754442f8363a16e6f5d51dce81a8a33e4453e00a4dd342acb76e0494140b0dc382397e00c7b241341bc49845d44ac09221812a4a31251c846105800358ccf11ccd05163754bf45d514455b034280f8b836862704826f0450942c3b0b2488441f9fe1cdd50940e1c5a46497c0c8a2164547105a6ed2a83ca15f45a4dc713cd6350e0e7fceb0f9c44cd7d0b0a067e0c12071515ba4cca0354252083f6dca08319158cc433ca8381bc11d63760cd4053b7546f2e8ef7546f095224fcef38dd57f9a540541754cd22ceb755903dda604d7c5fcfa65158514c3154a08320d165e56415816c25514812820c6401917e0b5f12e829385f0c337c6c1d55b37d2e6dd7f645632a163
private def digitsPage7 : Nat := 0x4859f0e4ff22cbe56c1b06c55818f72441e178926301f67ca71e5b735425028655ccce3560f820200b0593fc28158ce07ca72d49f1ec874887b89056584c05e54572062078e009d6f1e45e1587324806078e07651359479894b533c0137004116255d8501142148482344e34603f3d9ae2a4c51509c4a4300c57127c3f8a9870297c3c89c551203ae382a41b3c8158b521011870386c0946a22cd92a45e15c6c5846f364a95f0c56b03a5f01b22c778dc91694381c03f0dc6c22c772e0520088b5f0770c08b8d9585146b2703f2f928352320608b802234800f0ad228a97c81818028f22400f10c75290660187038c4e8d22a2ac288d601444021d06b0546c8a87706c1b3462a4203a0091a0862a8d0b503c69065940a02e21cc48012c75cc55c4af6ba348cd77208741ace38016e350908c8e01751d13c8a0b885365222bc406505e4ac6c4fcf2364a92353f07c828c5210103a83c1f3110807c8a8c0c52d02609552348868bc5519cb45b0a7208671e02602157154675f20629c690389f5f0956752c1d0ec43401235612d00e488790e81f4b11423ced8b9784a80d8b46f3b5220943e1d0304895641c90555268a977074663b4300ac0603201254741ac9f1f4b41c4770a0b81c4901dc3e8b22b5e0b45586f0c02b111770e62a078b0198b434977434ec2ee255b06b8a81d0101c000103685d766298a20c4497a89c0b24c3519ce83549f281ae4495f4640a0c0ab2f62614c7f3ec672ac3624835895d86501b34476755be7bcfb310dc6c8872480d1506906ce273d7f404fb1dcf32a8251802a5f0dc324f3121374313c89053404fb3281c0f0690c4440a9050287503a21781290c0be4e1b486cb63714f4e0c32f80d780a381223580c43589c1c52828cae
private def digitsPage8 : Nat := 0x13911158ab5861d38235810ae5edad724b9094370fc271dd586b971155370dc27158108f9050296104e219390c285a06b4a844c832e8674b07f2203115456348af934632d11b27c2719c812c003930e951d790912217427869bd071c57364b064c0798291602b068271159139a171582b15122761c1475ac919d8140313cc65074fb650851585239991399941e4e40764004c651f56307c0456c0d1dda90845063da55f5ac098f23cca417c797944f2501321da916ca78e51b6514c7e8e43809e1411b650503809e36d8f3941f3722d6a0c215815929b2611143f914925a5364670549c1a4107224336d2f3a5c8909441c4aa1556d139ea921a5115367502c2040f4391a91cd40088054c0a56c495445d4092c8203115815531e304d1b8bcc13a08330031181e419a1046de7694263c91c20d5f5dc8146d7d91c216c0f21dc15235612791414dda22a257356c0846c150085f0f62055f6f4c216d580acaa4f56804646914313cde55da4457d855ec8a220202d0670d5792692a0857720621085cd2e0676c0701002190cc22e4850b1742e05504c255e1ea90a3904c2516c57469583fa41901cd33c1c4ac8321c0e2dc5d8edc87208014d3f094842e11f4805d8fe060963e4a05503886734760041c74e3d2c0c1158252e874124d98f0dd7b0b50f8aa2e1cb5586c83dd37917a338eb4549f720811bcfe0bcec879975141e8b9c83f8526750688c795a15a1a4833090d2156c078784acf31dc9e69c82894b533c5f4fc5d1c483278dd788870789e3fa3b48c137d0cf07a06798584d0b92717c3057b791d35e8d8308ff4a0153046f354ff03415304312d4ba5c8dd279343c854301d90d4c215825764205ccc604d21158158ea396c9b4318dd6b08b2dc9734013
private def digitsPage9 : Nat := 0x6f0d0151612620b1460f3a4ce7308b5c625764e930609568278bc5620c9c34d541e0f37acb50dc252214c6ea578b0016b1eb2dcd383cef184951e5ca639ac0c13720d79488f4338c20c467158ee20ceb895063741c0802c1581a094292049f00481214315849c5e4b40a5d207cc21bc782c81b338295f06d83ccf959c51c4901a43e9544c2c96b6f8b20c08b95176274c23b4560945a06d3b018c24ed655ac200953430d1c4207b5040a4d0c32222f19a532d5a40388d334b8169765d4304dd293fda9648910c9c421ce84c8782e87d2e90a040116f5214b48a0cc30335a54180a3442627cec3341c4b48089c255a1a94d11c83d1d6948a31467025a90211c83db8364c583c1c6a5a319c084720f3dc0a4d09c0951c538708ea4083c1f070eb3a0436b0c52d0252a0b8168da5799f6b0560d4691de2a1a4772d42c3a0aa45c572c0562e0834dcb24108d054cd4dcb80322a1694d420048a804345228a8160120f010fa1e48f2088d2a0c1168276b25183d6c208c20a1371dc59369a988e0f2909e8a81d140302f875110701641d1e4c219c251643e1d42a0e0ff948047041d3089c094d1219180212883ce41b41c0840015c56584aa1c0081748647623175574762f158251249e0c4ff5f15f2d630694b521d2b4d0e8219571e55f1a4e80f17c1f4c43a0be489b7945212bd9463c736b8c0095a8764313448b0f179158c00c4d122dad91a4422c5d88da5280e078e239414a7d6306b8145c55f0e9797641a15479620297642b0b0f712e24761a5145c52bc7f30856300d12359a6341905a503fa0f13959068672f09a09e0f4be0f5b12f3a62581dc591c182c11176da42340e89c605e57b094260382d03c771f9fb0f84322d1d46c7d2805d93c545842c2c120
private def digitsPage10 : Nat := 0x1d5100f8b8431bc2bc572a9201d529428079781c91c3009a5f2d501071ce5c4a80dc280aca45362f120282c9d9385c96c4b2535ca5054292c60158543cd2b92ccd34e1c5300a0dc153ce276b50089c5630c2001d0034dfd73d4135a4b07c6d24025028c118179429a518e060c0d33d25e5445d419a5870a83ba5e97a076941c735c528c6e5e5b5470693bd032d1464dc6c344e35b0ae42ce9628cf2dd463b8b57149c0941b280806280c618a03e97d628043160f6b0014bdac535ba080371b16d6e1ad18e0f392403f1ac0b0581b0be15a196e033499ab9197c3a5384a617395d640daa80c1b3002c4256d6e9bf83c751517c2e25a9741f6b03e2e0d31dc3e34c1f404300accd10cd334c151d4436ee0f07c015f6465f0f002448029700792f85dd640d7c0314e06c2545a065025c7d65b67ca708433395bf8360f07cd34be4083cd3911a5919c51e4e2454c5400c315848530e85c986401a591a510985534cb80b9473c13b22d4777d0333cab0551c3b045138334b502345342e4aa3885d96a004ecc751c8120d1e3fc1a09cdb91cb80c51c2257e694215f40a121200950c461ce24025029204f10c0952961955729766957e024254e1920641a219519663f91e1c96647801b12a05d7e9c651ccf07030150270991c395b7220c356d221f408734fe441c0344266ddcd8742c3b455510e1171cd7ee25094825d01a0f09f1ac1c918ee09d572cc795342f158240942c09d1c1383c6dc434882756cfe27d4a23c384fc0a09c48368e088c790bcb5338cf8245b1d0084701f10043154c36f13b3357d83c01958ce400ef6b0b50e06a531ac33d003bcb204c55548f74dc755b60f5aa58608870346f10c692c9ce83ccf0717c22c1f1701e34e4e89cb97987554865
private def digitsPage11 : Nat := 0x9b11c03d1c03d6d5a66a3dca63646c285bd99db80205d3d50d150251797106d1856d4b1b113178ed31594345348c573559bb3101b344481b10f12e21228890dc0e1d05d1e9255ddbc0900e549743a0e34705d194de045bc0b174028e80903738d1c4653f4380569a6b424986093c23e6a17805045131502c8b9a60152e3dc882707a4a63b8b49c5a26a452694613c1751c0951231e219001c1bcf3488ab1c42a2310f3b4242a8253f8ab0a88c401061502547d344715005169025641b2659a0a91dc1447a6793c7a4dc258757415c656e48c14d3427055094f50151c094f51940594c0f2a9372a53409a6795c2e4016932c6a2cd1c0b8560954412500016651e41c160b9095b806c372a640038ab03d1e0701f2fc0a094f219c189026799853208b86042a3f92b414091b0653dd4e3f8991586c0ad1c0141c06c2b20cb90a81c1e621901dd20a21470367726507d611593c47036991b21542560a4025d9e211445b5c4124260ec18900710242e28e370704d6748c32db36123e2fceb798485907a3ce1d0516498e32220e02acc315a3b95d4e21d736ecd72352b3816598a61659bb082038790088c1c14c8d0555d0f86b4001c0ec79315257e19b5d56f0a849728d3338660a84e2d1bd334da2c1ce728fc2c1bd92cf3430ff1584e72901180c24ac284f4fc5064b4f40a1010558428168fc92ccd34e063d25e111a417c2a978a40aa5e34cb4696478711f2ac7510d927047b144c3214481a9b8706604004e0e10a7397e3002506e2f6e0fc400b02a8251d5204920d46e2f121130b0b2671d07414c0a4853fc28080290a05a0b0c05b94084e4496c1f6f1c11710a0a113550f7428b02c0070f8aa06d5c1d5ce27d1b92cf70203642959779704315b3cc3e42882
private def digitsPage12 : Nat := 0x20c451984b74d060d03e2d0e183c832a857334b2315762e9a419c870943b204f40c0254d09083cc50d1f2784dc1e40d2144306cf40cde55d0571dc440cc1c6585a3cccd22a115f1ca4001c3153d3b45d1682b8b9ce809d1745005ee6c17490509d15f4ee279d110ce06392c694572146c9086e192006393c3fcd66e146745d10cda52206c0287a4a44f9c1769003390045509d19697b31d7f040250248d6108414d6c5ac1c71cb662da509426240d171d8b69640065132e42c3cca97b88a76d6c1998b7a01c298c2024150413f610532116c228455b0178e4882ccd1296427504514d8b0710b33dd91c5f3715ac07db0241072e1560ad427197a278086e008175ce0c1345e9ca372026a0906c888309125c1206b01f7de6f17c260953b179f83f65295a025ed7a474302ac752a1f4370e56b0b57f4c93717b7398e064062c0517c5dc4a01b15440021ce224b52a4696b043168b57381e3d8b27b83b9b41b09a085e5ce83c553c81e7ba6e07cdc6e1205d96b1458b5c813491582fc5d62d6b1461c739f8728276e2237d4828747120d1e065204f5f82d4656e18b42cfe3885c0dc0e9421c62c4d72554770366c5b87e0b573a065016c62e1c5b4c1174a56c60662c560943119c1538c9e2501f1603119cb90941f1758b7e0b5714cf0ec3314c5a06c1c0cc1f315251e049098ed1690a0141c43c603bc1c1e5372702a2d9ea1e4a0610261459d0b51e1b0262702a0acb6071ea1e4e53f8f756ca915c6c1d4df0d5c7110ed47ca95e1c7428250d93c4edf73248a2e0d13d41c17c872a42e3bc514249c225a41c1293c66d0ec79395253a0f34456b9011802c0e0943003e670701107c83094140dcc8884ef7ec182c03b3bc1c010531cc866b0656e240439b89004d
private def digitsPage13 : Nat := 0x405d6936764ed1b2d4a8120a2294a34dc259ea7914a399e06030c204d1b820cdf46c83150df7485c1f4016686c1d5ca33a6e0dc75729242081b1d4269cdf2338371b1ca2e1071b032830ce500561210c194d9194d873cce719f19dd7d470b837cce9ba772cc70414ed369290d8ce440511d0ec1b0b74adb80f85c8a57d33992690540948726c682767602028150a904c53638400fc9a949ac9597d274a52956d16d589d9684a436974d9269ce33a6d6e91972d221be0b238a26ac51081a4094903384a958978456d0b05f4640a1d4a414c5e530a414e4f20c54360a45c0d567c550de577919f338257116d6bcd5718d5879813080920c2521181354ce93cd81592268c291e59933a5682e273382c1e6568e611170dc5d02556c1a2f85d125eb170f93c8be2a85b235202d53b1f60a220c32245d042001f6177f8e34ac0a120b83b91c268eb170ce338eb2d4de0ede5934363a09c028be54deb3e45c1a04a2d4ce4b4cf9d5eb508253a067478b03f07a028830546e2809e7c0a79d06e36143289957c8c92145620cc2465225c45f6e11c0a0aa0d5244eda60418441a357e21101e7337d3b9c58b33c453e8ca884428b9843b937314cf1240f43dac845323dc8787488194364610b7c0ca5d0250392278d72826726b1a56f558094583b1454d1546e272644c5328475c4b8150a01d5382a4b822d9d22ca32d67135c8f5a04428ca3538cf12cc537083240431109211588644ff8f9d11d0ec2f8783850f5f4cf308560942a4a40762c432a8898fdb63d1ad7903b7fdcf9c07f02828094be2ca0f9c18b694782413f1544311dd141c2c21c28430ff10cf32d47f744dd428b2894b20cc82158b83b02883d7605c896902819db68fc3b0cd3e794730d23e4fcd902848
private def digitsPage14 : Nat := 0x7e5109c17f8922e1b9a44ad8194a836861501de06bc5a01e13096152f21c802520a425028b62e0b0854250913b3420d2c215474260921d041d98551d172770f8b80da09948ee2a425685bf854d51805d7665240a1c080250917024a0b640a26852f3701c696475a4090acff3b8a87817e390014097e3e5ac0057e3506d1e4a91b083158df020fd96dbf685a15643d33c0c17191178a92205615425639f5685e4565c421d22024715fd401e6456b1a15643d5a4b9095c964a4a194798ec612d4cf2c0d53689d19c481dcd4661223c929351ed37103a08258e40e0f8200425746e367c9ed1ad373685b2f8371e4d52d99027826120832a4b814d3f5742820d0d3ad81356550b49c72cee834d08eded2e02b0a0753d92aa04a27c8d4540254588517ccc1e4d40281b0dc483646079103318b563e802cd14414f25c8d599077094b803a4e3557e40cd433cd93a0b67d5e3364df9305240c020840a0c071808d9038ac36dc74707714d017f93d0f918588152401a15ca9750db090252e9050f917290fd0bdb639e3951cb66955f57dd834425090c21dd2028de033067100a94827f9fe7e8152058436101bc2f848124a3879ea404dd8922e208988ee6d9f4020851f094986900e2ac7787a66054b9470b35298b42cdd0700290dd50864782de60a64e080d53a5c59b51d2e12227865355d24053448920404792200a081a8330404827901e7c6691d94808480a5639b02a030291cc94a7a3e6020f8b85ea3b53c88034d17659a341be3199f3712d38c5e6e087094789e8cc3809e3e4084705d9e982711b80b46e17246371a44fcf2038b86f17a476288a4019e88d05513318118b4019de7c3712d36c084827b72cd50b13f20c290adb837e17440014ed4609c015f5ce
private def digitsPage15 : Nat := 0x1dc3e2c16e16cf72cc38571112c09d5b9399d8f6064b5506095317107c41120b948a605c912a18c937093209af41d09038d36c4ce172060c0f2364d23385e2a4ce2c9cc1717d37209568a80d9b89ea6c0b1c44142465cbf7182c094870280e2211c871f9610ce274a5171566041e7e5255e8ce3702c0a0290980f0060f3394e30cd85f5ac4e4671203e6e0cd06cd1460c95d2489583e10e703080a2403e6e1f983c0f365226e00183e298497a3388f0a0670a4606b81f105f92395a58a2e324d63082508098304316b0c9005f8370db36058158831212172520470c66b0045b40f2306b4a1220dd065c1403441a5903d3911c0d8c66b2403441a6ec160f49254449118e4901f84346c0ac821d1993b8fd1710e150b31200a70d731d0251b0d102573385ac438481500a70cb334474304251b0d1024e1918e7134c77742c0286c4682f45c270d8695553e6e4466708c470a934455592550f42e4a42f028250bd1c28685380a45c03d9a1874811c0f49d902682ccec1214e5ccc10205c3080a344543051c559aa61d4d160572ac8354489488743b0d90a5a956c572d59c22daa2d668008e4094c15d0240bd4d1183f2a43756c4305a380f421012401dc3e3f4220f4ee20c9e06c2e30c48470d63045726e0f47077290a65c0831520639240008019d42e1002b7765f380a46f556080e361202174e079190370e005430175448081c6f4cc098be17e0c7c9ef19c6c6d9243a1d678cf02825578c39809ce63dc73c1183455d150885ccb69de842d51c44c77765f951cab2e425280771ad023c1d507db3028150906a471d62c0d6281473c8be6c1b49fcdc7bc7016d01041b4371ac2d42d6f2366d8b31d0c316a092862ca10ad0301f57c053405c1461541c2427065
private def digitsPage16 : Nat := 0xb12b364302ce0c7a22a735255dc743088d91e2a2446c2a80d9ea2a44927590520745163dd536d8a51e00a268980032095582486910cbb5b9d666d4d47c7021d3b034f2100383e46866cc7084db8a8d48194e4a5735022a4b50327cdb071cd33d778852f3a8f306e1e819778852f2d4db7bd2f3a9f807c5c2750a6c0aa5494d6bd570214c6f5183e0903fc2b9294d7390a6b1a802cd16c80c385d459db65359d2bce14294d158c00901a1b40c165772be0853c981a4d07bcc9572177bcd95f22070e1a07cc62b10a3bdbd1b5d008071530f86f14d2850a04cd16f6685ccd115527868c607cdc2ac156a21e2d8106fdb332c1a158ab3b85c880866f4cd41c540550c034562d8d3891594be0f83c493d0333c8282404917159570cd8b8874fdf97305c2bc490d9450cd2c7e42021d740ac5c3ca243a5212b1a5310b218e07310e10cda5311ae42979765a5311bd18da183d2f372473dc2c3081a240f82dcf40e0e46494e5520f3fa2f83cec018e2390c55f6313ddb8270c05a4f23445c3f0ec3fc282c84903cdf8894c03c786e20f5f4e416cc05740f34534358e47558794448151938e4f56ecfa310f93dc252ac482a0a0134f5264b688998498e44616906ca06ecdb8108e56cd753811820d35f6364dc252a415420f70282522cb80c12a35e884bce456c551d457494d45900a1501b0c10c1e802005d56b0f0505d53c17c505391b5390cc2137122154ee570c713cf0570082a445505125f85d2791d2be47555c659d646e6474140b584f20251f1762f40c9e2ad20a1c0291e6c310d37a1d48f8d33846391e4721a7c5f8ea7a2062a9375d02415c2f2195c115c721917570b64497e5592b1202f02a1e45d1d2be470d86c1614418167591b991c0291e6c350db
private def digitsPage17 : Nat := 0x3ccd15c10f95d4d884c70b5dd6a05e8ea0d021208bd2c35055120c08251c5908e551610943143daf5903d2a4281a5af5b43d084d408a014396d8a821484e357431585381d9444a6238a80a120c20bc1a13a211422a0bcec14112300250c41a1404e3d14d4b002a38836ec9f3c112009200d9120d09f008db1411b300250d8698a87c838ab20cf78a8250206e51947824825ad64140018a912389154f11e7e22a44c258056b699690283627025175b20c9a60d8e80d8a90f44c8a8db4800f1e4503dcc2095a30982457609195f84b0d92a564781693000a1d4240d87744cb90d9741de5c8a84b7e12631d2d2a45a0cc5213c7d158253085a6489a4b84b138d212c338b4c2094ab3b52b929bb2684e699bb4852c6691d46c0d1583e1b090549128bd9a4762f93d2d44525664086717a8854f330e84e108884c2584250c48547d0f49a6c149108928d4b0015a0f73e0261540848103528501422a46c4b478260286750cc22cc508a84b0211c06855a31f883d12140744b002070ed3e0ab4f4656e089399c5074e61e4e9174ee790652acc13b17e0b0cc2f9b770d6e2cc1d1f4e6021201e036034ee7c18a5101d4604006cd177d7e5ece6699402dce6195c5695ec5f4ee471ed5f9f97399b17d584d1118a4703089016c0a3c1112451b2ccec3b8d90f85b2a825290be1a85b6ee538a8f2025ff79236855204d0ee7e6044481d7357e404090a1441f66946e75a2d7a5f8e62dcfe6c9344c95402120421cd0d8268a9401ed1b66c0a024b90968a178c119592124e87346d8b85a0c68a0747d004e64462134425068a10205a0c4ab8b9ec494494710e591c5856475e91e7749a0f11d5dd013f9b702177004e666d8a2409c1e9154f20c09855021203080a4dc523f97a
private def digitsPage18 : Nat := 0x1753b3080a3c8aa19c275022a6741d7fa0e56c560547527d4614e2a420e40101d8a8aa9009f1fd341f62a27c617f947539df1ec25025538a853314db8742c3b83654c21098378a8451b5037e01c280a41e856240c25a4096494207cad6e0d9859429080904d6d798881689e304c66d67f5352140dca455294d1370563c2a1ca9288f1a4535c5ce37a7f92e7f0bcb3304ee01027125031e5f6240aa9195b154752e592248492dcac2d4ad00c040993421d40381411e67f010dc4ed84a454a2d4151c51c430d8778462d4872a048168836059901dce48513095824649e4f59f3ad060ad6809984175c683425056393628f484c6255c561cd83cc8d500d6484b53a0b860482080152352b6827f9a12119d180d80a095114841f2c5871c5614a4b63c5f98a8b59fc3817c6b38d71555118a8b50119b734d90a03e4ee2f3e660a44344018763c480a1754bc874a0a409408039786fd21856156fda54a56910c4235d2f8560f4a0561c4370fdb840a06485772082c5d03e5846a292154bcf20908f3a6151397b69577444d109409020200cc729096d4140a5868e0f0080cc0845d12968dc8b9dd590a9138338556c4941c91c5d09888a421c4756515025214f2948e33821c7b602300252e4a910d1180a8f73920470d2444335da233d04b4498f024151dce00b4fc3d03b6518f89cc2478d61d176268338a512308255503e3d14d5d8430c5401605619dca0c5cf98244a3d9657d9b43976268f453d164e1b0444464214d0948720c194ed468a5745849c3a00d2f9b0810f04451c0903e0693544663694028a9700b5af034903081a9a596445354499a44406138415944e44a2f0185e12db25da310b458054b91a8313641f6522f9b16821cf8151c343d76619ba2095d
private def digitsPage19 : Nat := 0x17c2a5818417e39426819d0e6625f92382d648c01a2467ddb800c793dd2b155dc1947941a501e52d3a5f863d8f58c2c0289c0981b4e140380fe58df841a238947903848275b71f4e6611d940e7458d8f3ecdb371dd4fcf8468150bc6a09d1c5c0530843106ceea4947084ea7321c4511151cbb8200a2f8aa4f11c03c2a7ed9d028aa120b82cc2a48056470254505525e03674c7009f85c4673c98495c1c8399d7f856094150802f5447f14d055840b0d8a90dcbe5460902875415613051c5469020809158c01ac0f3b9119f59b0ec363659b3167d7e12012675414281d68985d0b4bc10478240d86b545304fd052a471168d066e901d49030a090fd512f80f0d99b31488095785d00a2a45a66e6507053098ab09490304b766e90885304bc1fa24d481d5f068242711c6c86d51db84711166d28160be4700f1fd9b95689076659d689994ad57cd451d8b07df82d4e951cfe2dc536ed34488252fdd9500e439e40158834dd84110a927e179fc7914c9f114200c4902705b1dca8754792a4e81b184055a6074783a088549070285a756111143d31c0462cc742c0f1dceb3a44a535092416123cbe208380a87b7f8bb45cf210c5d3ac103691c1759f1a4b8704d20e0ae7ec6104e0a2f81b30116560bf29051419761e41c36cf966d402349c3446703d4e0b4e03901d390c72605632da4168bca042a9f4d41383822449290765342e0b0ff54c6945d8489584290561b02a2da37839a58956c544754dc2b4c82e51a25838042d4290acc03b8090a175546258a8a029151675fe545711c2258a8b527025471991180436c212a0e4418d436cbe1b1376122a14cc5086061b0751ec27368741e4db649a61e5e03785a1d4250296467079010e48a9df3c09f158671b07b
private def digitsPage20 : Nat := 0x128130281b1502b1318094402a580461c1d78c62148284581d7d4d568c5b219a884957028482401d6f4282a81d7d4e1246742ac71208656e1922a0254dced0a493384919d1983a5e030c483fc3e111c70f02c5d0310695c350b449856585a30f9bc354d3a0a979fd7d3d5f07d5031e4533541d2edd6370d45717c31cbb7589a428ef7b5bd2ac480960a0f0595891b570ef2281c72c20158d50be6d46c9f7b02021c0a0547815453878e127de1080252363c37c27a15c08b82009c1c004dc324a95717c408871b02a330651251b660522187115036075989b0565842041c6f5b55c352965f1260b00a09890040b8a555c46db315937095b177065364124ed0a3d4ba19c6c28cc81d20912436258f52e0d1309c9004c92e56132580250013d5031e0851245b488863340a1dc093bcec4cc019c0300ac2009438020fe1e4eb3681d148f219c080941a26836084963245166d90656110f6074f03f0c41b500d30a8cc224b33693c0d99978cd30e9e324011938fe640d37c9ab6983d118792396d3dcc33fc4823ca0501f00b5a806cff828bd500d367c79900e4124360a161a2294698791acec12934028705b639834f5265903920e650e13697d204bf29c51845f09c1212c9c1845e30f5217eca43cc6567ca42885979428300d8080595b4732e49c098677f2601859f205792d1790ad6934cd004c44094711bd19608b226087488559c0b248432144dc0dc481363a431b567d211585469025124d12e29318803752925740a3f9a712837038b24188c3f414144953927d2e0433addd0e0c830867102784188b83a7d3904a6519b374118b5a61e45a0ad843f8990ac262652d919067e02017c30a38df0941a610d6a38640f00a120904a435695fc59018698997b4cb
private def digitsPage21 : Nat := 0x2d48c5022a4702e009a551e007e22a6ecd78a9f88a9fe009124499a1d86b22c692e04844d0f1a22a8a8b42e4901a41b120468a8582e4560ac558a88b8a9127e00249486214ab06ca170cc83890328134090f5508e61b544300a61bcd1489bb494e643d1f73e8e22d7f510ed0c0a01548b2d4e640c2c56c246bc442885d060793f97b4bd694d2394e0e2331ef65619404c356c4834647725426417f500b70b92521d69094830910e7366a50942501cd3440a1940933075838803f913585821959b399258e4e6229125ec6d0850175a7a038ab23d1f75a1e2c0b455120404b40c29a4816a9c68a3c80e096472d0802298a7349c02c2409801a699b200fe04c0a1254e2d22a2edcd4440a2e4153442a4a4075dc88028b9150207981b085292859b094f20e02c1dcb836a2a3f81d73699a64566a27a5511c629014781b2e440480268a88f0048a39a7a398b47f88a4497b070ec544d91c140342384c4d08e41f3f95f83c6b85606240aa2860f125fe854517345620d347aa0a835c5028752a9b8a3df87fc6d398832e4832e4aa0943e061fb714e2551d94550f6b05183ced3442556c751a8a0490e23922a4d0675c62a54571078e4160b57e19b33d94328f9114fa050f93dc6b0a62e2661d4dc9a75967229880719b488550d12003c17325b248036259260d0083240405d782bc340d0c9010527ee6c228961fd946a42c1590c4827fa6041255200985d10495021204104d9b2096a1b8435cb4a4271944170401230fd050322cd3f0a0310285d24cb6128d403c364641d948860762f0c02b1e41d36e6c0100d19c56470543a1b96513931194329399b0174857605032258340444c3fa230853f585134f03154cfe944ff0a054488400f15e5d0c3584f32910508821
private def digitsPage22 : Nat := 0x2300f9e8f980a024e52c4499a798584d0b927146305ac812794497b361b07995a10c30111f929c883602538dcc3f62f2c2306b40f3f49a29c9e09dcd0d5454640a44c371749e67cce574672e8b09929d5f5ac3093f06c8321d821798e7ecdc958083621c6641e6b62c371ac735f95b54f094557309e338dc6b17a83ccf150900d8d23f5ac22025028651dc67040898a85c0100f270e82348c6b1c2651f841c2c46426364830400d6b20f0900e0be1d09c0b4b5217e1123b8a98a82f170213512209a2a77174071986b19a471c93d09a4491d4b54d0fc374891c158438a874309694885a8a91c3b9a00dc48364108a987171525742c039740e22a9542f21d2b2e0cc8a99a031f8055370d994172253dc26875374e43509c0b19827098ab8a932348660119a3152188dac83d128a88c070123c9a4666032d41c2291d15922038830951c3a04e488ab20e2d9492d269fe0dc4861cb5524892cc6f0f99f54c9041c6a690891262a270c02e1dc8a8b5475f82d5949ac0d158550567f836318a9ac8aa400048c3152566c55584253c89e481f8449214b48709561414d9541af4bd011b58f284250ad3f44d97545d9218083a29c6915d3a01b5c8d019c28208987984388cdb3f8281c4823dc1f36d194158235cdb5da866f8d07a96e502391e40a280e8455d836e397e20f8181c300257417543c868712f43561354782d025124a55e2154441c2d03e5c8a264215696152d0514fcf84d02820d0622c518560f5edcd3d06663d5f49675640ea57d125edfb40cdf7d121688e33a11c2d9878862a2090ca6c212322a1a431710d4070687e0c35841b0ae2a3f9119650394420711a83ccbf32c8c109878a951281033fc58008212302e03c8b8a9f8008bb61ce3038755691c
private def digitsPage23 : Nat := 0x3d07b5b91a4ca1d3b03f5701b9184557d125482c30448098085906e481f93557e5f525729fd78586795251581519d95729e54057b57cf10bddc5fa7d7b1f05f55f6590f354e1040d92f974325ac668f83000a0dc756eddc2d48b0710a4946e248743b94e47025098f23d09f1ed541581b20c1a21a2f88c661f46e4480c3a0b88166626a310289c221160dc3f55120668b524c1a4911e47066268e32cc8e471681384441a2f198b5449fe6d84c6a02c0ad86130bf8adb69ac6906c822f62b5544c4486e538a2a419648937301d06914d831b6105224dd436928e6d8325351b6686149432254ca288564dcc12251c11e0b6949f0a52803c2b4d046421200dc3f830cd7e4b55b48730c480a4363110d231992395a2d5ac0ac48481a67e4c4329a51190aa3a783350a504693257c119a42340e10d415f0468109c8c40a224a26920c42041184c6494c566cc33fcab2f96e238f07bd4c3cdc1381ce65602591bb6519663ca03b8b50b45619c09094a93b92759cb53a9d903d7a159d91b07180cf16b12f071ef3c5dc0e0ec36827495fe4611e0283c6697b41c2c0dc4321d340206a1dc3e1aa1aa10517e15f7358f3e493208675744436838610184f40a5855d5d0286e03c060dc43056270153cd292818640c3c4f545281030e15d120155f844a7cf5888e9640cf279b830c1b3fc480e0e62817d548c3038356c42d3997a494381dc56560be8240f89187010c56518f3ec0a0950c4bd451509c280675b4f586a0d4bd7f3717f6557a39804650d8308d93a23d3f4d4900c53e98f3edac9ea7c57c823fc3e97e9e52d12314ec3b8704891e5a57a40d64764995344565a5f5c1ce3e867270561b15a655030719657ccf0289006c58489d903e259f1016395b7986c2e843
private def digitsPage24 : Nat := 0x3181b0946c0ad240bc2e8f8b1149f8448a2094be479af2f5a7005f861c744ac6c2e4690f84a29937610c24a51e0fa6861c48151b91a5871206c0282643c8c61e0c7e22a2202c3a08754cab335214b5aa6e90f535877e113240775f10997268220c0874b8584696d84c4205c45c25414a0690262f8d744856094b606c746d8f21311246c028a804159ef3ec513111e56c263cd097bd7c5c4c45f08b7906c5848b3cc55a39ce7be4b73486330ed5c4ab475b60318f07c310541b1516483d8e71415584a234e0f6824564171878e16306d01144270b330d223cde434c1f1b53d4580e30c8522dce870dc0c8a220c6054c81738ce370ce051fb158671502528a786b8141b4dc83ce80384816938220b58a81f3cc1b1c4b680e501b4048a8ca1cc73094562d81b4888b06c2622d7143ced2ae1e5c62a2c4617e19b33def3f4b91500a1a4f2799971947f1a47772814a81f24010a5dd124b0ef6719a0517b808712a918365df071c763cf04ecd30e58f7bd961b16101c7b3c0b457d8f2815f4b5171a4607cdb65dcd14d2397b1ce6ac5c5d95f3dcf81b0370b43e4718e759aa6e9d66f43106c6c240f05f09d7955f1d4830f88f1391246c873de3920a1c7b1e57582419c8b460d04b5e5739de5c176268cd57d963080a0c5130548d2d1d65053b3048b1755f028b80a0750c47d2d15f3717f3055422c9e57d7f4421a76027761676958a5e94c5500f654d7758b35500a120820807b2e05a5041f6547b5382506d541e290971417155f4b0ca288d5148c50ecc52bcca63dac32c2c1c4835c0bf70e717c84519c372fe1c70cfa9455f7988716029778cb939e57c90aa38883082688e1c3d0fa9455f4959e4195f269ec35517278da57d0a45cda3e50a5710a3260e1489f
private def digitsPage25 : Nat := 0x9a8d292d1320d2192e5d2a4691fc250aca992e5d329cd8f9793e48d02c242f15e7b4e1205cd9f1d8869d881cca6957b3fca91c44872460470c66e8b35a50d5cd998c4950044c0a63d0bc27484c62cd692981b344116ba687e1128f4264782d470fd318016a8716e90d8f5d04902f4843b319f84492544c9c80414699b64c609478360fa688a922540245d0d93508c06d22479744c42c57454300145d02e69e2a14d55479740d83e9a22a085f82ecd49904c29008095cb249b6831121382104025364be3b8568a9256d8029a20f010dc714c653015095646b60f6806d06c834886083ce115055021f83b8e15508d0547506cec6ec956554c0dc153b10f95df881d7d624da1589e9717d8c275818ca6203b14cfa1f8fb7e2253d15f7bc1f208fb310dc21c1b150566e06c5cda91d4ba21dc4232688c1ae30825344e3584f795e8343e2a9a0ca7e0260ddd9654893864b1d50d220567be4b3b8b96564b9164e996303299f6aa2d71a0d7922f434261d4c038c8f181ae31804a8dcd33cef2d14d3e56921409169926987936e4463e253bc766ba020ec79762176f17934e1380c3e880bf7603b36d8c620562ac6c92c3f059b90acc0204f292d847c58c34cd515a606e5f07c64b738f219d343acd58f9ce160561a4b902550385ca1706c2e5dd1587f37dfd630037d8da1a509358e03c9ce92d9a474c66957169d71052a22adba1582820a50204141a47746d0a5f24b7fc5605561281a092e39585430908553613164154dc8d34c3e92e4b84ca246e4f0dc28081412814d92e576687b62262a86614214d92e2c6f5415f10a5057c4208d4ac0905431640a29124b93c6d371cd318d507cc97ee7814a4e2306e32c83424ab2ac4843c610f5f8490203002f484c94343b
private def digitsPage26 : Nat := 0x7b49d400c9739ca0d09216c25611d978d060714d4b22e419cc1ce11145ce1f5fd0d0c99112f3703e2e0b20f843824691ddb14c889261b9410361a9f8071872249809036300693dd741c81c7e1871a4373a0a227d00434ff038281615447c7a2889f005f83d1874486c1c5c730c772ad7c4491b7e20f61d613011c4366d0d11d5102f4911c0d92d7e0c9494702981b2414e570a1234d10dcf8571206f217171122e0312d60d2d512098be35912004c95ed92028091b13d1dc195a4b00809c161222f8a9648ff56e118343e9409a2c8770399930de50283e121dc051ff2c9e40b00a3fcb206d7a940ba690265119934de409475550893fc732691d2ca2f485ad2d4b0914690387709497551f95e8d3170b738c9e37cb443dcd7395d3f0091d0ba19ca76b11e101b85847706dff5e9cd2d5fb231519b55403c1b099996b8516b0ee3445a2d85c0614c30cd137c4a43c1b2a8833594e6650f170361a53420cab0ca2f274ce4908237d927ee5633a5320caa19e3164a9f3380819c0e0943e338df5589303cb3550cea71fb170dc2100968ccb0948c7950f7922f6b020095450fc686486a6b62c20c250dc0806c3e5b4f7168ec7705664a616b4b022020095587640e5a59293de4221457e459275e53705183ccf5c48d03c8c7e18f3e60257d5d416906aded354dc1fc7e45ca809037234f117439050bd21c544891e3297195e54a927f7be7a63d63280901683e038356d8592a4e80b41f630ad92ca88f9ef685cd270250424b764b696d8c685a53e602620f209027290dc495cd5dce81b03e110815bd11818581b1165be0f855cd329d83e64e89d0d2f43f0981a69e023b91e0fe4b760ee32a5c7924b734dc63dd8329ae7614521c8d0ddb24ca3e79026241370dccb
private def digitsPage27 : Nat := 0x28c5927c1c07681928fe43cd48a91827085345515ccc93bc250d9340989f8a8871d490544d13605932426090c95462a22c1c148f56b0c20a00a4a52b3c8d94760e468820bd743fc1a2fa0b441f82d5b0101a9099a941cff16cb8a962b690ed0388b344622182355c2b345995dc919f4218a8047345a0c6211664b4c80b3dc19824b92e15392c6a270491dcc192db66841411d69020c04880956d0a92d612710a1243e92d4c568b7794b2024c306db84885592d693fde56746330937028370a08e0fcb20b1052c82858639985e5418632e0832a8315717a1724b18d59684160c4f322cee278a130431794250dd4c5a41b641bd298c00954c429d90c569794b75f106941840d6077946392cdc268aa081132485a0c2137817734c3e10c380fda1894f4098f20b68e6ce06170b283cf4300252e43e340088c5f57915992e7da0dc5488262402506c66204d3240251248d3ce5534c66274475903c60a707041e208d1068756e973438af1243c428d0078dc92c1c2906c06ceea0db66f60f564751c52421a8734cb421a5a5dc13154782055c418d91a592041bd31125070d44bccd004d3351470a8bf7660334da509c089e41b344f20904f579e008530438813349c0947828486a395c648481c4c34805a040a16f5254702b48a18998300ac133dc361c490539c4325bd72cbd21c29326a512071480c960954344c98797c229255dc21070cf154240957410d696e4217e1270722a8a97a4941c16425385742903135c1d8a821084302edf88aa4066dce7047372a7a204c00dc3f279443f1cd7ca114b0c93be7a404f97380a120b37706a021f8028aa0d8241ad02401b8444c97956830d139aa13178380d0cb2e55b1d45e3dd104810483cef494200a09c76498530c1
private def digitsPage28 : Nat := 0x22cd17a92566e2a8a855398b62a1255dcd148051450e13259b92c3b1f67a1ec7d9ea1764c5443120068f740c13a8d264bce95fa7592dc515c252ad224827520ea64be1766a1a0b4e965425028c3098ea398d35e99b5ecb533c795a071428c91e4e209d0a326382e80a094a9180811ecdc144ca1ee178e0d90411e098c20dc36364370243f0d8b34b6a60e5b0874d91012d485ce7c8ca5e4250c129764714a10a326383296d6e436050c36428e96d59551218d9e440c0a120373003f2a4fc594a930cfc914250200aa7c6d6f5b8021001e5e5918b810c481d5b9739ce429dc790ac3a0b84286d7be2f7fe4b735641907430481264a283ca28342da7a0f96e0708192038896e2310586d375f8910090a0636828f2560733c04328cf37447310cd4288c24849240250287b3087b28c8a404c25397b42a1b3255c3bc7b44d54464a3584c2228cd3fc56124153c9113c68828d1232451375cd270c0345731b5dc6edf88a8430c1a9330fd14df69b62a61d5d15025100a93ad1b084f30c0590051b145bc0946c608a9538593259a0f86c2401b461ac440c98e19d8aa2a0119b63d63060b085c1a5452e4be8e40c0a27031098834e10f0607d26025029502d1036d07d4bcdc3bcd31b55b1586c0acd14a8fea042016c9c32d983847943cd4398cf1fca9460d085d9a7e0313cd7089d72878d321c253d9932e81b3a0b482d0f031933dc311d4835b56877ca35dd8857c24038c00c1f92d61e34c871a4152701b2350285cc93a9eb428794d4059ce762a4a13300d24025428a94327f5717c85c1c3c41a772172d0773ccc0878e985cc9539a8054f3324802ed2f3719b1a45410c6f8b8570edf88e0311b0540a40f5e60e32a9666ccf8a8434dc267e0530841c8a9879ce76
private def digitsPage29 : Nat := 0x557a4cc520701d8a8553c8361ea2a8a8b8098c95c42b2f8282a83e3be098a826324ef2e03b148f52d40466c312a86c3cca439d773100f1a5c18004734d5f91d6b358cb15db0100aa2e1f814cc220c260a1a302a670582107187010d5270cb1c42b0b81034c533bcd340d6435cd54492622cb6845031f5922d04f2e09006c8a3551b324b427cba02d22364c93bd253082524856054b81651b435124752e40df02ecd476477090674b1429b13c478a94d07a325120ac1a0b942448d32985619cc256cb80a84922cb91501a124a325e576757d448d1090d60c42f4a53c4727f3045d6cc216f4ee279a26f669860d554c740a43027a681c4b90b914085e79701c2a431570254885a5f0a39057c885fe838f2024c2a387b5f08a3c848028b49a666160562f867359d60e127429561d0be470b43408111280560980a91d15961125921bd8628e7d0852f2e01b1bc52070b446c9f1ed1b4341c7e6420c0382292a07053324560ac551248c1499a9b0521ec590c1221bd2c6028514421734cf63d630b47e44d2b0acee7a99a0ecca5187b5dd88760d1154af280e11b45c92c7b85c09120bea459a8b8c22e448260c3481ef18d4f220903de79a9d5992c7f9d0ab0551f7242b668d30c0714a5ef86a888687d92e46329cd4462100a2a8a9f83d0f7091dc6a168519b66f4628a82149404345221ea7a2d8e18e4644a5fd2047b9e90a43d7165e171f45985cc9661475f07d166175382c02848054c9619475f0dc9d52a3082c028130c1295fce15f10a91cc9571181015c5f07d352794285d86809121142f4a51ed7c2280e094ab47dd6345d60c0b499a184292f91cc00941a28d2091c81884a31b8194826d294a1a927f15c562a8be0dc5921a477b125085401b11809105
private def digitsPage30 : Nat := 0x9110e04d2216ce195ce643ce6364b422ce62e08b0c01519c251dcd4164e62d10f370e643d3f3c80a0dc6b3c4e65715c166a943cdc9c5dc094370fc85a9ca5570049018f638b274d2115437350f53502a0dc10098d457171351220a82a150562e01a572375c40c054713518f3d4b27942d3e8e162478344e616cb85f171484dc6219b19c372d8537703d7e1878a874218300f8ec8e828094264a8d7600441497a0701d435bb04d45a04fe43cd48a88b0f81b4603f44217324d90dc8b06cc91497a8a867055422e0c93bc150a0201111b22c520ec8b892173266a469190a0703de090f89f3243e1e961094b8164c93b1bd0722a3d4b503854094d11ed1810e23494770b4ee4447b7f9a24497a7e0b50d456530690f9548111b99977068be30025248ee021bd149ea148d90bde96951b89ce8350d20e16ea956b64d0716c9a3668e4dc25348560de1d26821181ba8ae961485c5d01a0fd1c2e1149989a1306930077999aa26a9800d591011c0fc1b068691203e5514c8ac85038432702522c4e9a11b20c905508b0641b9a090094300ac44aa089008285584422dd4244216762a0117c22dd84281f2e0095842510de5725ef3c0b20a0b916aa63c1ad34dff7c07b3f05a2ac312a1ad3290a178a91a814445d46d9111705b2a80a0c0be364b0684dc154be2a0564dc152e8313a0a82d211050a842814874240c537029ba324770f8244dd1341d0a2c8f0324b22b6537380d20c572f8d95512aa990e68c70094780c568364c17be4b420672345b2a07f32a4b9445b0957110e6a32a4b08e54371ef794d31a57c6b4582a4572e4135319001d0a3bc6d7347d2a0a30607d1c11e1b818324a34bcef63cb2781c9654f05c4cf3290a3bd002c8187941f0ee2a208f706857
private def digitsPage31 : Nat := 0x53d8251d90326710d0751c4382883443ca2684b50d100684dc324ef011903706d9d4a03b92f07c0c029ef054b264a4b46e5b18cb82ac752d09f92e450b08529a3e2c8a3030b096da191cba1742619d3f4cd0343dd0080c08216b8e8a60450885dab4bccf0d5581645b2ac3e38662398ad180200bd2265c5913d8f164562fe578dc3d399031b675181503b82a429275795f2d61a3295b1d528489546e4e1284282e41a0f8930f843024c35346f2a8250250a06d751e5f67b0b52915a06c3e8b2390283e3011f42a397b1ce06cd142921349ca530c1795ab174ee429ec4010a384b00bcc092d221c424429ca7b61a1729691ccf8fc0463cca9d4670dd257f9a43b4f20383c204a409c083da50630d3764d51ec8b06c5a304ee669e77e1450943f06dc47654c89203325e8328362401b4d0403264d3281c1b4263c9ba09d113723e280b47291b795b45ed253dc19568a47664b090480c4a46ae4b63048054e806e4b1ee1aaa9ff5e518324291bc23868ca3a03e304ee798871bd343b9a58302809574874d2386135d0253dd4f3255c2bd1b371975423e324270655840d087b24b1b5cd1b47966c693a27f8c1f10a91944c374fc108692a7b1ba2680d73c1a154752e492730281d41b1a47f9fe4611c491607547d9336423795f22e03145c70308ed22de9059f136409094551a46e3baa763457158ab20cd92e1082e1132aa7f28a54925ec7ca4b7342d2202b06d2a2108b42099716176e0371218e4218f33c552f8c063d710a903a50dc328e82f86733040398a03c8675a0f72988ba39128ad25314dc716403667f66a460581a098df4a95b28cec1c240398b566c8b7de21144f45b46c308be0be572da504458803ca95f03b5dc0c57dcd3d06643cd55fe06794ad
private def digitsPage32 : Nat := 0x4c8c2a38a59314d4b4be038560d4a0418b2328922f8251d435355f05701a0dd1e308f046cc920c256901b2e089aad004b6442d5d23b15d028282a629288e67c9ec1e4fe07434570b45a02c12020664b05f0d5398b52ed5c399d84be75175d9400d3656130b055491b75c16e5fd004ed2f22d84400d36564b63cca4b607765b84012f4eda42700b63d844013b2d6079fe74218eb85cd392ce67c08602152441032d64b399ff3255c51d7e758f25746f470c95719f9d4f09d0cf9a854464e11d54e4b97d9a4dc2b42d6a01521c717e17f0225b6fd0f3712b5746c2ddb8a42a13725ba587939a172fc5f0d4284fd450a8bf2793f51603399f040c1a2ac750a8ee6ecad1e4e633d2f9a4dc07c0c49c6c2414e5f049260b5326a34bd5f339d63c0c95f15f1f47b280470e00a0a1373c54502df96c5ef11c1b3c1ab2c1b52c8380d4a03b4902e01a208f784c6d3c0b2738b5338e985cc20945f168f347dec85c6e165be725dc6c5ab3a50028d924bd003255c1b56473d907e0c93255c5f4b22d675078843d990794f12a93764c55575dc1785d1f5001fda71f403024251c55c3a1009a5a146cdc0c4545856e221000e1743a21d2c9be8c0c92d254379a10a91740245674af4dd139a8f069e5c9955c6e80e0e07f1f4033251b739d29d4d35f15f4dcc0540eb92c2a2887d1ed176ad256e90d19d1b1fc3c00dce9fca0311006b9ef40081610795edf234cce400b2535995b4770951f8792f6f039648c2608775392f758b49c4cf6656d09488640772e1920e5f296ca3649004bcea2c81f1b67557dd84f0751c4430d807289425fcc21564b5a4ff0b8633055492c498e1005506955e4b5700a2e41506c6f365cf92c1e4b1b9304b85090040079729a1172077492f28820
private def digitsPage33 : Nat := 0xa8ccaa5a4b33823a5253a8d323dc7120d3f8746b0f9c5a8da140d542484908cbe1209034cd9869c592c4834cd9714635f4f0324d9120318c4bc18e9433aad92d7e2c8d9021007bde51e4ce23c256c60657049364d5384b5790f52a425179147e1a118c0c451ba224c06c45a4f5f814cca4012d7caa364c564c8ed2e4f31954c1d240a8d40a8cc202455ab158022a7714a334cd986aa370ca3288d55e6a31b900324b0ab0fb5fcb504d7f30858068312794c18ea33ecb0916534bd00324077c9027bcf034cce7b1955318f568d34000a240250f8d93c0d3328fb6554c3041f2e03192cc934d035fd2f18c79024ff9a86a3c2ac7be6a64ea348673328b29a99363d5ea8def7e2aeab4d37bc63298c23b4d585d797bd7f402968f4b9155246dd70ab079401c503848385b82ca4bab1009fcf06e1f90f6403f8533d6a3a5a6f7408821cbd3d03c0f479316a3a52534bc091216968c0c2c0ea094ed20cab2e22092e1aa74ea7ca9615c2558409124d908cea3c15f0a1372ce1d30cb8305280ac4944089a40cea58b22c8f0825a134e7534c8b38579400ff4895b0b93b3251820d00555ec7920c4b4b0570b54bca23547d28d005e40c571b8094491b02a8a5ec00c0c1e52f9d57c2d1c5a8e175e4a33243106dce7c8ea6acb29d4ca3396a57e40648362bdc507ce82e45a122907c1041fcb31ac9234dc1738a9094aa1a4938e5ce1d4b92e0d324c7e57a7f59e7592ce62d55f3ec44054c2240191246996c44560c22a9131f47fa365d91aa09712d40d06080e15e64b3ba741c4c0028433687b204ca9fc7b85e4b2b607338a23547d5e60d929641747d0d10611c730d07016c562a87121a271707d39a742b4799d4d35f0c957c1a038352811b3251b64d4c3c15c0c665
private def digitsPage34 : Nat := 0xd91686e95ca233a4b34d7916c57764d9ab55c92cd35e410ab64b34c2d1ba57288ceab64b34ca2828ceab55c92cd328a0833aad5724b34cd92a41033aad92cd33397eab4e65f11806cfb880dc820a234ead92cd95e5a1288d36494e288ce5f8e634e0882aad984a234d925382dab668288d39a0a234c6eab64b6f17e288d339a3696cd33645a648ceab64b985ec34c6b3b0368980c92ce696cd38208892cfba9cd534cd91de2696c0c92ce634da118c6134d79764d986aa3339ec34ead5e4e67b0a2570d35f4dc186a334c885843e3c29eab01f63cb296da01f5505e5ec1858f0b17e0dd132e0a24a97d98688372a3684b208cce570b2a8da134d5c2e05a3d5640b592680e63397e289143e00a238f40d4b20f4639023fa8cd3a8da392dbc3657e5e47a1ad189024b39979869ec0f0193644763d5c2c8d392c3e2e12796cd56e950578a292d79a8cce2c823268ce2caa36806334c537e4f13acce2c97e63da0a8c6e531bc3b97e92d5ca425763cd3370ee19636668c55e85c92ce62cc5b1c01b3ddceab0ce2c863a40d3338ea63cd30f01911ce15718f2c9a163cfb2c8d3915a02883e45c032a674abce64bc690f8102880c7c9eca8c282e64b6de53a8dad79244338827e06c151734603695cad18cdc3992f024480c690899e430c483fd0008d694003e024281acc237a907bcc356cc92e0d97be4b18e96a8cce3f80a121642897f5f1c518e3694ce64bc1305d930a9031f63007c0c068aa2f8f75fe7fa8cca1806b820e1a8def1f5108ba202cd3b34de7
private def digitsPage (i : Nat) : Nat := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then digitsPage0 else digitsPage1) else (if i < 3 then digitsPage2 else digitsPage3)) else (if i < 6 then (if i < 5 then digitsPage4 else digitsPage5) else (if i < 7 then digitsPage6 else digitsPage7))) else (if i < 12 then (if i < 10 then (if i < 9 then digitsPage8 else digitsPage9) else (if i < 11 then digitsPage10 else digitsPage11)) else (if i < 14 then (if i < 13 then digitsPage12 else digitsPage13) else (if i < 15 then digitsPage14 else (if i < 16 then digitsPage15 else digitsPage16))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then digitsPage17 else digitsPage18) else (if i < 20 then digitsPage19 else digitsPage20)) else (if i < 23 then (if i < 22 then digitsPage21 else digitsPage22) else (if i < 24 then digitsPage23 else (if i < 25 then digitsPage24 else digitsPage25)))) else (if i < 30 then (if i < 28 then (if i < 27 then digitsPage26 else digitsPage27) else (if i < 29 then digitsPage28 else digitsPage29)) else (if i < 32 then (if i < 31 then digitsPage30 else digitsPage31) else (if i < 33 then digitsPage32 else (if i < 34 then digitsPage33 else digitsPage34))))))
private def digits (i : Nat) : Nat := ((digitsPage (i/512)) >>> (10*(i%512))) % (1 <<< 10)
private def get (p : Nat) : Nat := moves (digits p % 688)

private def trial113 (i : Nat) : Trial := (if i < 41 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then ⟨109,0x7c0040000000000000000000000000,0⟩ else ⟨112,0x7c2040000000000000000000000000,547⟩) else (if i < 3 then ⟨103,0x7d2040000000000000000000000000,1463⟩ else (if i < 4 then ⟨110,0x7d20c0000000000000000000000000,2598⟩ else ⟨84,0x7d60c0000000000000000000000000,3699⟩))) else (if i < 7 then (if i < 6 then ⟨93,0x7d60c0001000000000000000000000,4774⟩ else ⟨98,0x7d60c0201000000000000000000000,5790⟩) else (if i < 8 then ⟨79,0x7d60c4201000000000000000000000,6883⟩ else (if i < 9 then ⟨101,0x7d60c4201080000000000000000000,7807⟩ else ⟨75,0x7d60e4201080000000000000000000,8627⟩)))) else (if i < 15 then (if i < 12 then (if i < 11 then ⟨81,0x7d60e4201088000000000000000000,9481⟩ else ⟨100,0x7d60e4201288000000000000000000,10281⟩) else (if i < 13 then ⟨83,0x7d60f4201288000000000000000000,10911⟩ else (if i < 14 then ⟨77,0x7d60f4201a88000000000000000000,11463⟩ else ⟨106,0x7d60f4201aa8000000000000000000,12025⟩))) else (if i < 17 then (if i < 16 then ⟨58,0x7d64f4201aa8000000000000000000,12549⟩ else ⟨80,0x7d64f4201aa8000400000000000000,13009⟩) else (if i < 18 then ⟨99,0x7d64f4201ba8000400000000000000,13452⟩ else (if i < 19 then ⟨92,0x7d64fc201ba8000400000000000000,13891⟩ else ⟨64,0x7d64fc301ba8000400000000000000,14243⟩))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then ⟨70,0x7d64fc301ba8010400000000000000,14518⟩ else ⟨48,0x7d64fc301ba8410400000000000000,14777⟩) else (if i < 23 then ⟨105,0x7d64fc301ba8410401000000000000,15056⟩ else (if i < 24 then ⟨61,0x7d66fc301ba8410401000000000000,15325⟩ else ⟨96,0x7d66fc301ba8412401000000000000,15539⟩))) else (if i < 27 then (if i < 26 then ⟨62,0x7d66fd301ba8412401000000000000,15768⟩ else ⟨82,0x7d66fd301ba8416401000000000000,15903⟩) else (if i < 28 then ⟨90,0x7d66fd301fa8416401000000000000,16047⟩ else (if i < 29 then ⟨74,0x7d66fd341fa8416401000000000000,16185⟩ else ⟨88,0x7d66fd341fac416401000000000000,16276⟩)))) else (if i < 35 then (if i < 32 then (if i < 31 then ⟨71,0x7d66fd351fac416401000000000000,16357⟩ else ⟨20,0x7d66fd351facc16401000000000000,16438⟩) else (if i < 33 then ⟨97,0x7d66fd351facc16401000000100000,16517⟩ else (if i < 34 then ⟨57,0x7d66ff351facc16401000000100000,16590⟩ else ⟨45,0x7d66ff351facc16601000000100000,16669⟩))) else (if i < 38 then (if i < 36 then ⟨21,0x7d66ff351facc16601200000100000,16748⟩ else (if i < 37 then ⟨59,0x7d66ff351facc16601200000300000,16822⟩ else ⟨78,0x7d66ff351facc16e01200000300000,16913⟩)) else (if i < 39 then ⟨66,0x7d66ff351fecc16e01200000300000,16987⟩ else (if i < 40 then ⟨46,0x7d66ff351fecc56e01200000300000,17047⟩ else ⟨87,0x7d66ff351fecc56e01600000300000,17090⟩)))))) else (if i < 61 then (if i < 51 then (if i < 46 then (if i < 43 then (if i < 42 then ⟨50,0x7d66ff359fecc56e01600000300000,17141⟩ else ⟨53,0x7d66ff359fecc56e05600000300000,17194⟩) else (if i < 44 then ⟨31,0x7d66ff359fecc56e25600000300000,17220⟩ else (if i < 45 then ⟨104,0x7d66ff359fecc56e25600080300000,17259⟩ else ⟨18,0x7d67ff359fecc56e25600080300000,17314⟩))) else (if i < 48 then (if i < 47 then ⟨65,0x7d67ff359fecc56e25600080340000,17356⟩ else ⟨47,0x7d67ff359fecc76e25600080340000,17403⟩) else (if i < 49 then ⟨73,0x7d67ff359fecc76e25e00080340000,17452⟩ else (if i < 50 then ⟨76,0x7d67ff359feec76e25e00080340000,17497⟩ else ⟨36,0x7d67ff359ffec76e25e00080340000,17524⟩)))) else (if i < 56 then (if i < 53 then (if i < 52 then ⟨49,0x7d67ff359ffec76e25e01080340000,17542⟩ else ⟨7,0x7d67ff359ffec76e27e01080340000,17563⟩) else (if i < 54 then ⟨15,0x7d67ff359ffec76e27e01080340080,17585⟩ else (if i < 55 then ⟨2,0x7d67ff359ffec76e27e01080348080,17608⟩ else ⟨27,0x7d67ff359ffec76e27e01080348084,17632⟩))) else (if i < 58 then (if i < 57 then ⟨56,0x7d67ff359ffec76e27e01088348084,17657⟩ else ⟨69,0x7d67ff359ffec76f27e01088348084,17684⟩) else (if i < 59 then ⟨33,0x7d67ff359ffee76f27e01088348084,17695⟩ else (if i < 60 then ⟨5,0x7d67ff359ffee76f27e01288348084,17700⟩ else ⟨107,0x7d67ff359ffee76f27e012883480a4,17707⟩))))) else (if i < 71 then (if i < 66 then (if i < 63 then (if i < 62 then ⟨17,0x7d6fff359ffee76f27e012883480a4,17715⟩ else ⟨25,0x7d6fff359ffee76f27e012883680a4,17719⟩) else (if i < 64 then ⟨30,0x7d6fff359ffee76f27e0128a3680a4,17727⟩ else (if i < 65 then ⟨44,0x7d6fff359ffee76f27e012ca3680a4,17734⟩ else ⟨26,0x7d6fff359ffee76f27f012ca3680a4,17743⟩))) else (if i < 68 then (if i < 67 then ⟨89,0x7d6fff359ffee76f27f012ce3680a4,17752⟩ else ⟨19,0x7d6fff379ffee76f27f012ce3680a4,17756⟩) else (if i < 69 then ⟨11,0x7d6fff379ffee76f27f012ce3e80a4,17763⟩ else (if i < 70 then ⟨37,0x7d6fff379ffee76f27f012ce3e88a4,17766⟩ else ⟨8,0x7d6fff379ffee76f27f032ce3e88a4,17773⟩)))) else (if i < 76 then (if i < 73 then (if i < 72 then ⟨1,0x7d6fff379ffee76f27f032ce3e89a4,17779⟩ else ⟨0,0x7d6fff379ffee76f27f032ce3e89a6,17786⟩) else (if i < 74 then ⟨108,0x7d6fff379ffee76f27f032ce3e89a7,17793⟩ else (if i < 75 then ⟨23,0x7d7fff379ffee76f27f032ce3e89a7,17801⟩ else ⟨40,0x7d7fff379ffee76f27f032cebe89a7,17806⟩))) else (if i < 79 then (if i < 77 then ⟨38,0x7d7fff379ffee76f27f132cebe89a7,17813⟩ else (if i < 78 then ⟨28,0x7d7fff379ffee76f27f172cebe89a7,17820⟩ else ⟨55,0x7d7fff379ffee76f27f172debe89a7,17827⟩)) else (if i < 80 then ⟨52,0x7d7fff379ffee76fa7f172debe89a7,17835⟩ else (if i < 81 then ⟨39,0x7d7fff379ffee76fb7f172debe89a7,17840⟩ else ⟨111,0x7d7fff379ffee76fb7f1f2debe89a7,17849⟩)))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem valid (p : Nat) : validMove 238 (get p) = true := by
  have h : (List.range 688).all (fun i => validMove 238 (moves i)) = true := by decide +kernel
  exact List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem rowsOk (x : Nat) (hx : x < board.width) : checkedRow 238 board x = true := by
  change x < 119 at hx
  lift x to Fin 119 using hx
  fin_cases x <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem initOk : checkedInitial 238 board = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checks113 (i : Fin 82) : trialCheck board get (row board 113) (trial113 i) = true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

private theorem seed113 {c : Nat → Bool} (hs : ∀ x < 238, c (238-1-x) = c x)
    (hr : c 113 = true) (tail : ∀ j, 113 < j → j ≤ 118 → c j = false) :
    ¬ Wins 238 c → Compatible board c (row board 113) ∧
      Blue c ((((((1 <<< 114) ||| (1 <<< 115)) ||| (1 <<< 116)) ||| (1 <<< 117)) ||| (1 <<< 118)) ||| cell board board.initial 113) := by
  intro hw
  exact ⟨row_compatible (geometry_ok hs hw) rowsOk hr,
    blueOr (blueOr (blueOr (blueOr (blueOr (blueSingle (tail 114 (by decide) (by decide))) (blueSingle (tail 115 (by decide) (by decide)))) (blueSingle (tail 116 (by decide) (by decide)))) (blueSingle (tail 117 (by decide) (by decide)))) (blueSingle (tail 118 (by decide) (by decide)))) (initial_compatible (geometry_ok hs hw) initOk 113 hr)⟩

end OMA.Pal16TailH2

open OMA.Pal16TailH2 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H2_R1_H2_R1.H2 := by
  intro c hr tail adm
  obtain ⟨hs, ha⟩ := adm
  have key : Wins 238 c :=
    by_trials board get (fun i : Fin 82 => trial113 i) rowsOk initOk valid
      (row board 113) ((((((1 <<< 114) ||| (1 <<< 115)) ||| (1 <<< 116)) ||| (1 <<< 117)) ||| (1 <<< 118)) ||| cell board board.initial 113) checks113 0xffff000000000000000000000000160 (by decide +kernel) (by decide +kernel) c hs
      (seed113 hs hr tail)
  obtain ⟨b, a, d, hd, fit, mono⟩ := key
  cases b with
  | false =>
    obtain ⟨t, ht, h⟩ := ha true a d hd fit
    have h' := mono t (by change t ≤ 15; change t < 16 at ht; omega)
    simp_all
  | true =>
    obtain ⟨t, ht, h⟩ := ha false a d hd fit
    have h' := mono t (by change t ≤ 2; change t < 3 at ht; omega)
    simp_all
