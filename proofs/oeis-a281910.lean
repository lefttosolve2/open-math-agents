import OMAStatements.S_oeis_a281910

/-! Exact optimal bound for seven successive partial sums of a sign sequence.
The lower bound follows from a finite tree of possible initial states.
The upper bound uses the seventh partial sums of a returning period of length 1664.
Contributed by @mikkolaaks0. -/

namespace A281910Proof

abbrev State := Fin 7 → ℤ

def step (s : State) (v : ℤ) : State :=
  fun i => v + ∑ j ∈ Finset.Iic i, s j

def probes : List ℕ := [1,2,3,4,6,8,12,16,20,24,32,48]

def admissible (s : State) : Prop :=
  |s 6| ≤ 2123 ∧ ∀ t ∈ probes,
    (((fun z : State => step z (-1))^[t]) s) 6 ≤ 2123 ∧
    -2123 ≤ (((fun z : State => step z 1)^[t]) s) 6

end A281910Proof

namespace A281910Proof

structure Vector where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  deriving DecidableEq

def encodeState (s : State) : Vector := ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6⟩

def advance (s : Vector) (v : ℤ) : Vector := ⟨v + s.a,
    v + s.a + s.b,
    v + s.a + s.b + s.c,
    v + s.a + s.b + s.c + s.d,
    v + s.a + s.b + s.c + s.d + s.e,
    v + s.a + s.b + s.c + s.d + s.e + s.f,
    v + s.a + s.b + s.c + s.d + s.e + s.f + s.g⟩

private theorem initialSegment (i : Fin 7) :
    Finset.Iic i = Finset.univ.filter (fun j : Fin 7 => j ≤ i) := by ext; simp

theorem advance_encode (s : State) (v : ℤ) :
    encodeState (step s v) = advance (encodeState s) v := by
  unfold encodeState step advance
  simp only [initialSegment, Finset.sum_filter, Fin.sum_univ_succ]
  change (⟨(v+(s 0+(0+(0+(0+(0+(0+(0+0)))))))),
    (v+(s 0+(s 1+(0+(0+(0+(0+(0+0)))))))),
    (v+(s 0+(s 1+(s 2+(0+(0+(0+(0+0)))))))),
    (v+(s 0+(s 1+(s 2+(s 3+(0+(0+(0+0)))))))),
    (v+(s 0+(s 1+(s 2+(s 3+(s 4+(0+(0+0)))))))),
    (v+(s 0+(s 1+(s 2+(s 3+(s 4+(s 5+(0+0)))))))),
    (v+(s 0+(s 1+(s 2+(s 3+(s 4+(s 5+(s 6+0))))))))⟩ : Vector) = _
  simp [add_assoc]

def pairing (w s : Vector) : ℤ := w.a * s.a + w.b * s.b + w.c * s.c + w.d * s.d + w.e * s.e + w.f * s.f + w.g * s.g

def backward (w : Vector) : Vector := ⟨w.a + w.b + w.c + w.d + w.e + w.f + w.g,
    w.b + w.c + w.d + w.e + w.f + w.g,
    w.c + w.d + w.e + w.f + w.g,
    w.d + w.e + w.f + w.g,
    w.e + w.f + w.g,
    w.f + w.g,
    w.g⟩

def mass (w : Vector) : ℤ := w.a + w.b + w.c + w.d + w.e + w.f + w.g

private theorem pairing_advance (w s : Vector) (v : ℤ) :
    pairing w (advance s v) = pairing (backward w) s + mass w * v := by
  simp only [pairing,advance,backward,mass]
  ring

def weights : ℕ → Vector × ℤ
  | 0 => (⟨0,0,0,0,0,0,1⟩, 0)
  | t+1 => let p := weights t; (backward p.1, p.2 + mass p.1)

theorem weights_correct (t : ℕ) (s : State) (v : ℤ) :
    (((fun z : State => step z v)^[t]) s) 6 =
    pairing (weights t).1 (encodeState s) + (weights t).2 * v := by
  induction t generalizing s with
  | zero => simp [weights,pairing,encodeState]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, advance_encode, pairing_advance]
    simp only [weights]
    ring

end A281910Proof

namespace A281910Proof

def planes : List (Vector × ℤ) :=
  [(⟨1,1,1,1,1,1,1⟩,1),
   (⟨7,6,5,4,3,2,1⟩,8),
   (⟨28,21,15,10,6,3,1⟩,36),
   (⟨84,56,35,20,10,4,1⟩,120),
   (⟨462,252,126,56,21,6,1⟩,792),
   (⟨1716,792,330,120,36,8,1⟩,3432),
   (⟨12376,4368,1365,364,78,12,1⟩,31824),
   (⟨54264,15504,3876,816,136,16,1⟩,170544),
   (⟨177100,42504,8855,1540,210,20,1⟩,657800),
   (⟨475020,98280,17550,2600,300,24,1⟩,2035800),
   (⟨2324784,376992,52360,5984,528,32,1⟩,12620256),
   (⟨22957480,2598960,249900,19600,1176,48,1⟩,177100560)]

set_option maxHeartbeats 0 in
private theorem planes_eq : probes.map weights = planes := by decide +kernel

def safe (s : Vector) : Bool :=
  decide (|s.g| ≤ 2123) && planes.all (fun p => decide (|pairing p.1 s| ≤ 2123 + p.2))

private theorem safe_of_admissible {s : State} (hs : admissible s) : safe (encodeState s) = true := by
  rw [safe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hs.1,?_⟩
  intro p hp
  rw [← planes_eq] at hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have ⟨hmin,hmax⟩ := hs.2 t ht
  rw [weights_correct] at hmin hmax
  apply decide_eq_true
  apply abs_le.mpr
  constructor <;> linarith

def possible : ℕ → Vector → Bool
  | 0, s => safe s
  | n+1, s => safe s && (possible n (advance s 1) || possible n (advance s (-1)))

private theorem path_possible (S : ℕ → State)
    (hs : ∀ n, S (n+1) = step (S n) 1 ∨ S (n+1) = step (S n) (-1))
    (hb : ∀ n, admissible (S n)) (t n : ℕ) : possible t (encodeState (S n)) = true := by
  induction t generalizing n with
  | zero => exact safe_of_admissible (hb n)
  | succ t ih =>
    rw [possible, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨safe_of_admissible (hb n),?_⟩
    have h := ih (n+1)
    rcases hs n with h' | h' <;> rw [h',advance_encode] at h
    · exact Or.inl h
    · exact Or.inr h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_path_to_depth : possible 106 ⟨0,0,0,0,0,0,0⟩ = false := by decide +kernel

theorem no_admissible_path (S : ℕ → State) (h0 : S 0 = fun _ => 0)
    (hs : ∀ n, S (n+1) = step (S n) 1 ∨ S (n+1) = step (S n) (-1))
    (hb : ∀ n, admissible (S n)) : False := by
  have h := path_possible S hs hb 106 0
  rw [h0] at h
  change possible 106 ⟨0,0,0,0,0,0,0⟩ = true at h
  simp only [no_path_to_depth] at h
  cases h

end A281910Proof

namespace A281910Proof

open PowerSeries OMA.S_oeis_a281910

private noncomputable def past (f : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => coeff n f

private theorem past_diff (f : PowerSeries ℤ) (n : ℕ) :
    past (f*(1-X)) (n+1) = past f (n+1) - past f n := by
  cases n <;> simp [past,mul_sub,coeff_succ_mul_X]

private noncomputable def layer (q : PowerSeries ℤ) (d n : ℕ) : ℤ := past (q*(1-X)^d) n

private theorem layer_succ (q : PowerSeries ℤ) (d n : ℕ) :
    layer q (d+1) (n+1) = layer q d (n+1) - layer q d n := by
  unfold layer
  rw [pow_succ,← mul_assoc]
  exact past_diff _ _

private noncomputable def trajectory (q : PowerSeries ℤ) (n : ℕ) : State :=
  fun i => layer q (6-i.val) n

private theorem trajectory_step (q : PowerSeries ℤ) (s : ℕ → ℤ)
    (he : q*(1-X)^7 = mk s) (n : ℕ) :
    trajectory q (n+1) = step (trajectory q n) (s n) := by
  have htop : layer q 7 (n+1) = s n := by simp [layer,he,past,coeff_mk]
  have h0 := layer_succ q 0 n
  have h1 := layer_succ q 1 n
  have h2 := layer_succ q 2 n
  have h3 := layer_succ q 3 n
  have h4 := layer_succ q 4 n
  have h5 := layer_succ q 5 n
  have h6 := layer_succ q 6 n
  have I0 : Finset.Iic (0 : Fin 7) = {0} := by decide
  have I1 : Finset.Iic (1 : Fin 7) = {0,1} := by decide
  have I2 : Finset.Iic (2 : Fin 7) = {0,1,2} := by decide
  have I3 : Finset.Iic (3 : Fin 7) = {0,1,2,3} := by decide
  have I4 : Finset.Iic (4 : Fin 7) = {0,1,2,3,4} := by decide
  have I5 : Finset.Iic (5 : Fin 7) = {0,1,2,3,4,5} := by decide
  have I6 : Finset.Iic (6 : Fin 7) = {0,1,2,3,4,5,6} := by decide
  funext i
  fin_cases i
  · change layer q 6 (n+1) = s n + ∑ j ∈ Finset.Iic (0 : Fin 7), layer q (6-j.val) n
    rw [I0]
    rw [Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 5 (n+1) = s n + ∑ j ∈ Finset.Iic (1 : Fin 7), layer q (6-j.val) n
    rw [I1]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 4 (n+1) = s n + ∑ j ∈ Finset.Iic (2 : Fin 7), layer q (6-j.val) n
    rw [I2]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 3 (n+1) = s n + ∑ j ∈ Finset.Iic (3 : Fin 7), layer q (6-j.val) n
    rw [I3]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 2 (n+1) = s n + ∑ j ∈ Finset.Iic (4 : Fin 7), layer q (6-j.val) n
    rw [I4]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 1 (n+1) = s n + ∑ j ∈ Finset.Iic (5 : Fin 7), layer q (6-j.val) n
    rw [I5]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]
  · change layer q 0 (n+1) = s n + ∑ j ∈ Finset.Iic (6 : Fin 7), layer q (6-j.val) n
    rw [I6]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    norm_num
    linarith only [htop,h0,h1,h2,h3,h4,h5,h6]

private theorem step_mono {s t : State} {u v : ℤ} (hs : s ≤ t) (hu : u ≤ v) :
    step s u ≤ step t v := by
  intro i
  apply add_le_add hu
  exact Finset.sum_le_sum (fun j _ => hs j)

private theorem enclosure (S : ℕ → State)
    (hs : ∀ n, S (n+1) = step (S n) 1 ∨ S (n+1) = step (S n) (-1)) (n t : ℕ) :
    ((fun z : State => step z (-1))^[t]) (S n) ≤ S (n+t) ∧
    S (n+t) ≤ ((fun z : State => step z 1)^[t]) (S n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← Nat.add_assoc]
    rcases hs (n+t) with h | h <;> rw [h] <;>
      exact ⟨step_mono ih.1 (by decide),step_mono ih.2 (by decide)⟩

theorem bounded_path (ha : Achievable 7 2123) :
    ∃ S : ℕ → State, S 0 = (fun _ => 0) ∧
      (∀ n, S (n+1) = step (S n) 1 ∨ S (n+1) = step (S n) (-1)) ∧
      ∀ n, admissible (S n) := by
  obtain ⟨s,hs,q,he,hq⟩ := ha
  let S := trajectory q
  have hb (n : ℕ) : |S n 6| ≤ 2123 := by
    cases n with
    | zero => change |(0:ℤ)| ≤ 2123; decide
    | succ n => simpa [S,trajectory,layer,past] using hq n
  have hstep (n : ℕ) : S (n+1) = step (S n) 1 ∨ S (n+1) = step (S n) (-1) := by
    rw [show S (n+1) = step (S n) (s n) from trajectory_step q s he n]
    rcases hs n with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e])
  refine ⟨S,rfl,hstep,?_⟩
  intro n
  refine ⟨hb n,fun t _ => ?_⟩
  have h := enclosure S hstep n t
  have b := abs_le.mp (hb (n+t))
  exact ⟨(h.1 6).trans b.2,b.1.trans (h.2 6)⟩

end A281910Proof

namespace A281910Proof

theorem not_achievable_2123 : ¬ OMA.S_oeis_a281910.Achievable 7 2123 := by
  intro h
  obtain ⟨S,h0,hs,hb⟩ := bounded_path h
  exact no_admissible_path S h0 hs hb

end A281910Proof

namespace SevenSums
open PowerSeries OMA.S_oeis_a281910

def back (f : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => f
  | n+1 => fun k => match k with
    | 0 => back f n 0
    | j+1 => back f n (j+1) - back f n j

def ahead (f : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => f
  | n+1 => fun k => ahead f n (k+1) - ahead f n k

theorem coeff_difference (f : ℕ → ℤ) (d k : ℕ) :
    coeff k (PowerSeries.mk f * (1-X)^d) = back f d k := by
  induction d generalizing k with
  | zero => simp [back]
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub]
    cases k with
    | zero => simpa [back] using ih 0
    | succ k => simp [back, ih]

theorem back_ahead (f : ℕ → ℤ) (d k : ℕ) : back f d (k+d) = ahead f d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    change back f d (k+d+1) - back f d (k+d) = ahead f d (k+1) - ahead f d k
    rw [show k+d+1=k+1+d by omega, ih, ih]

theorem ahead_mod (f : ℕ → ℤ) (p : ℕ) (hf : ∀ k, f k = f (k%p)) (d k : ℕ) :
    ahead f d k = ahead f d (k%p) := by
  induction d generalizing k with
  | zero => exact hf k
  | succ d ih =>
    change ahead f d (k+1) - ahead f d k = ahead f d (k%p+1) - ahead f d (k%p)
    conv_lhs => rw [ih (k+1), ih k]
    conv_rhs => rw [ih (k%p+1)]
    rw [Nat.mod_add_mod]

def difference7 (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  f (k+7) - 7*f (k+6) + 21*f (k+5) - 35*f (k+4) +
    35*f (k+3) - 21*f (k+2) + 7*f (k+1) - f k

theorem ahead7 (f : ℕ → ℤ) (k : ℕ) : ahead f 7 k = difference7 f k := by
  simp only [ahead, difference7, Nat.add_assoc]
  ring

def values : ℕ := 0x80040020010008004002001001803405206506885f44ea3bd2a79c651faad1630b5d5bb2d65601a6d4d322e8f7a6c62f6150c9b34b726e150cbc46ac3c922112e3a4a57f2e0178cbcb5c82c714f79bf47ca0f0f3271e36a9b0cdcf73d3dd21491ee99b518aab9613b3e5a4acad5cea82501a5cd1b984b3e51d90e4470b3919da8fb786f48ca7314f4b165caafbd83fc266032f196dcb0654aa88535f94647522850e085b43222291919184b7a70d414a3c52a29414619f84d5a5411de89141fa004fbb7d93fb20d512890e4cda8c157fb3b5caaf0d77eb885912a553d79314389ed8e126712f99648a9d5262899438a1e50f28493ec9cd4d025f12e098a4ea2949604bdd66c3799df500888347b25693599eb509a88942c9ee4d5252d1a78483d79c44cf05ef2c094e0a3752f2b8976ccc46f83c720591098d247e24151e88d3456a2310ef874441a28d1a090449c25953099914c3a5992628ee452a17d0497fc3f49fb100682a42e225119b90549c25953169a94df27253939c04d726592f69604a3a4c12318fc46aa2790a67f33c09c10d0d6152de1618af459b2f41970ddd79441fa3852d89d4508286d3e99a1495227501478238a9b40d776db3969ead0948fb4d62929587b0b58cabb551aa044b022c100576436f19d8c5a6002f49780bb95d72e516ccb2656e2a514b8a415262a015b4b525ee31a99dcd5b6d33721b80d946a83411984c9d65433d1b1ce7c7dd44e25b547baf95c62f9d802bd95bb2b9947999047ba215090847440a3b52f7a19558acc5716bb75d9ae09655ab5515a6591fe86e3f51de4e3f6e035d9abcd726d537f1cb8ebd7893d41ee0f707aa3c99de8ecd75f3b41e0cf5c7e440f21510fd89844f22450e884c40f9fccf9b7b33d39eb0f867eb410a1811438de48724ad26091a474226d06d7c13a21b2ccc46142f517a8c2d66e3759e110588d44b6a7a9483a6e53729113ec98d48a225d0437bd3b81cf8e5072d3a51de8f6d7f841ba1b512a8ac458a29511586541ca030fc87c73dd1f00fb380441d21d11548d547823e51e38de462a2b91408a0458233d1f392a4ad260d33e9a94cea5e12718df4371fa8eb26c2316968ca5b4d6252928499a5272d398fcdb976b3eba0450207d33b09b20c3757227111fc8ae471266157cc356eb3de21ed2349914ef28114139f74eb26c131c9784ba26153559e1511a9a955eaeb58c2cc966fb2a5872ba958aaa55472a054f7a78537a9614569e24bd23d10ab7a837c1950b9656b29f9534b2960e3561d7501c8ad495a5f53399884a1a35909c7bb3971adccc763d3241a10dd877740ca3112d39fc5382af55bcad254e290d3a395446ba19500a7ba3c19d70e7f7283889be0dba6c23551a60d1d68f34d1abcd9a6f33901d4cf157c43fe20b90aa86c437a1710677f93d99da8e4e6f23689b1cda76f33901d50f107b53ea9f90fc17cc3d59e14ec87533ae1e18fa784246525813eca7d573aca5679b2056ba9a53c0947454a040f0970d35719a8c8463632299b4d576fe3b11f550a88db4b2a7b14d3ad7597adb9726ba05cd2e216e3b5d5a7ad25692b4a5a2acc9613ac6532a79d29e8a23f39c9ccd95c329b13409324952619474b3162835e9d28f8882343121fd0f585740c9f1ced27083569980c4f6083021870c9c6953749d00f1f7ce3fa1ff4fd07b73b71c48d516372e195489d449222910c88714692619508bbc68c39f9fa50f98ee49aa53526c8f44472034ef76e532a9758ae252d2879468a9d5aa3139af4ec280644f246d2e19954c1a4e917e81c3af9a64bb953c26412349244d82ad1838dcd7d446326b14ecb155be2e856fdb15536264913679e35917acaaf4ff27113eca805a430c9a48e097693dd9fe504883f42721550af85842c21610b085842c21610af85542720fd0487f93dd9da4e0969230c9690a804fb27113fcaaf5eb3591e791369925362c556fdba15be2c554ec9ac4631f50dcd60e2ad136092448d26414f0bb96993afa07117e93a4c1a6552e191b44f2018ec26bd31396a8a9d51a28794b4ae25d632a9b94ef780d44723d126c94d49aa3b90f97e939f9a30bbc54226191a487143222912489d45522e198dcd517123b71edcfd07fd3fa1f38f1f7403749a54c9c61c3021820c4f6603569c20ed27c740ca15d0f587f431208cf8874a35e98a0b3151d26192549324d029b170ccd97273f3a28929e9e7532ab19613b325a2ad29692b495a7ad756e3b885cd2e81726b6e597ab5d4d39ec4b2a36d0a87d53b11bf8d5766d32298d8c8466a3571c34f09810454a51d3c0a6956bac81679b29573a9f53ec9604652108fa77863ae1d4cec87853d59f30fc17e43ea9ed4f107543901bccda76c73689bc8e4e76a3d99fe506785c437a1b10aa82e3fe1f10f157533901bccd9a6af34d1a3cd1d6983551b08dba6f83889ca0e7f75c3c19ee900a86546ba5513a3a4354e2b495bcabd53827f12d38c440c9ddcdd868432418f4cc76b73971eed09c8d64a1a62133997d495a2b501c75d3561838b2954d29f95acb9665437c1ea10ab8f44bd2789456a58537a9e14f7a815472a9558aaea5872ca966fb3258c2bad55ea6a511a7853559854ba25e131c9b04eb27dd413a044ef264523487b3de1bacc3555f26611c48ae47f27115c8c376c83b09f4d0208113eb9dacdb963f2d3949c99a4a12529358a5b5a33169b08eb27ea437237d2719784cea6a533e9834ad24a91f38cf45822811408ae462a3791e38f9478235515487441d2010fb37c03dd1f1cfc880c41ca1951158a5458a2b112a86d41b9fe0f6d77a3a51cb4e5073e3b81ef504389748a26353eca4453729b94839ea4b6a35105878437599b8c2d5ea2f51850cc46cb3a21f0506d89b474246926092b48723791438604109facf867ac3d39eccf9b7f340fa1310e889144f22610fd85440f1f90f5c7833b41d7cecd77a3c99ea8f707b83d41e24ebd72e37f1b54d726af35d9b80e3f7793f521b91fe996515aad5655b825d9aedd716b31558a8652f78ed440a11d09088547ba641479ae65bb2f65802be75c62be547b96d44e1f74e7c6c733d1950c9d6613411aa0d946e03721b4cd5b67731a97b8b5256d2a01498a4152e2a515b8b265b32e5175cbb95e02f49800c5a67636f1d910058b04b0281151aaed58cac2d587a4a4d623ed0947ab3969b6cd776d038a9e0901489d49526853e9a1b50827512d88e141f9e50ddd65c2f4166caf45862de1854d0d7043c09fcd0a689e46aa3f12319304a3a5812f69964d727013939c94df26a531696549c241519b89442e20a90067ec3f49ff104985f452a3b92629664c3a64530996549c24111a08a3441a1d10ef88c456a34d1e890547e23491098163c71be0cc45db2b894bca375382c097bccf07113d7a1211a794b4d527b942ca22509a7ad35995a47b220d00877d37999b0bdd58129493a898a4b825f13409cd4fb284943ca1e50e2899498a9d5922f999c4e127b6438a4c53d7a955912e2177ebc35caaced57fa304cda4391288353fb1f64fbb80141fa2451de9504d5a7e1461a5052a28f14149c34b7a46119188a432216d0e08a1475251935fa2154aac196dcbc6603309983fbef5caac594f49cc48ca1bcfb776a3919c2ce447643e5212d1b9973501aa095ceb2b5a4acf9613aae518a66d1ee8523dd1cf4dcf6c336a9c78f3283c47ca6fd4f7b1c5c82f2d78cb8057f29292e38843c91ab0bc454326e12dc9b35432f61b18f7a8ba4d329b5601b595bb2d75630ab451fa7192a78ef44ea17d068819405200d001
def top (k : ℕ) : ℤ := (((values >>> (13*(k%1664))) %8192 : ℕ) : ℤ) - 4096

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : Achievable 7 2124 := by
  let q : PowerSeries ℤ := PowerSeries.mk top
  let s := fun k => coeff k (q*(1-X)^7)
  have period : ∀ k, top k = top (k%1664) := by intro k; simp [top]
  have sign0 : ∀ k ∈ List.range 7, back top 7 k = 1 ∨ back top 7 k = -1 := by decide +kernel
  have sign1 : ∀ k ∈ List.range 1664, difference7 top k = 1 ∨ difference7 top k = -1 := by decide +kernel
  have bound : ∀ k ∈ List.range 1664, |top k| ≤ 2124 := by decide +kernel
  refine ⟨s, ?_, q, ?_, ?_⟩
  · intro k
    change coeff k (PowerSeries.mk top * (1-X)^7) = 1 ∨ _
    change coeff k (PowerSeries.mk top * (1-X)^7) = 1 ∨ coeff k (PowerSeries.mk top * (1-X)^7) = -1
    rw [coeff_difference]
    by_cases small : k<7
    · exact sign0 k (List.mem_range.mpr small)
    · obtain ⟨t,ht⟩ : ∃ t, k=t+7 := ⟨k-7,by omega⟩
      rw [ht,back_ahead,ahead_mod top 1664 period,ahead7]
      exact sign1 _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  · ext k
    simp [s]
  · intro k
    rw [show coeff k q = top k from PowerSeries.coeff_mk _ _, period k]
    exact bound _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

end SevenSums

namespace SevenSums
open OMA.S_oeis_a281910

theorem of_lower (lower : ¬ Achievable 7 2123) : a 7 = 2124 := by
  let S := {m : ℕ | Achievable 7 m}
  have member : 2124 ∈ S := upper
  have attained : sInf S ∈ S := Nat.sInf_mem ⟨_,member⟩
  have below : sInf S ≤ 2124 := Nat.sInf_le member
  change sInf S = 2124
  by_contra h
  have small : sInf S ≤ 2123 := by omega
  obtain ⟨s,hs,q,hq,hb⟩ := attained
  apply lower
  exact ⟨s,hs,q,hq,fun k => (hb k).trans (by exact_mod_cast small)⟩

end SevenSums

theorem OMA.solution : type_of% @OMA.S_oeis_a281910.main :=
  SevenSums.of_lower A281910Proof.not_achievable_2123
