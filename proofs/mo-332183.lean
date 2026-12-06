import OMAStatements.S_mo_332183
namespace OMA.Cex

structure Cons where
  prem : List ℕ
  pos : ℕ
  neg : ℕ
deriving DecidableEq

def Cons.Sat (c : Cons) (x : ℕ → Bool) : Prop :=
  (∀ m ∈ c.prem, ∃ i, m.testBit i = true ∧ x i = true) →
    (∃ i, c.pos.testBit i = true ∧ x i = true) ∨ (∃ i, c.neg.testBit i = true ∧ x i = false)

def Cons.fals (c : Cons) (T F : ℕ) : Bool :=
  c.prem.all (fun m => m &&& T != 0) && (c.pos &&& F == c.pos) && (c.neg &&& T == c.neg)

inductive Tree where
  | leaf (k : ℕ)
  | node (b : ℕ) (t f : Tree)

def check (cs : List Cons) : Tree → ℕ → ℕ → Bool
  | .leaf k, T, F => match cs[k]? with
    | some c => c.fals T F
    | none => false
  | .node b t f, T, F => check cs t (T ||| 2 ^ b) F && check cs f T (F ||| 2 ^ b)

def Agree (x : ℕ → Bool) (T F : ℕ) : Prop :=
  (∀ i, T.testBit i = true → x i = true) ∧ (∀ i, F.testBit i = true → x i = false)

theorem exists_bit {n : ℕ} (h : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra hc
  exact h (Nat.zero_of_testBit_eq_false (fun i => by
    cases hb : n.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hc))

theorem fals_sound (c : Cons) (T F : ℕ) (x : ℕ → Bool) (hA : Agree x T F)
    (h : c.fals T F = true) : ¬ c.Sat x := by
  unfold Cons.fals at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro hs
  have := hs (fun m hm => by
    obtain ⟨i, hi⟩ := exists_bit (h1 m hm)
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact ⟨i, hi.1, hA.1 i hi.2⟩)
  rcases this with ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩
  · have : (c.pos &&& F).testBit i = true := by rw [h2]; exact hi
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    rw [hA.2 i this.2] at hx; exact Bool.false_ne_true hx
  · have : (c.neg &&& T).testBit i = true := by rw [h3]; exact hi
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    rw [hA.1 i this.2] at hx; exact absurd hx (by decide)

theorem check_sound (cs : List Cons) (x : ℕ → Bool) :
    ∀ (t : Tree) (T F : ℕ), check cs t T F = true → Agree x T F → ∃ c ∈ cs, ¬ c.Sat x := by
  intro t
  induction t with
  | leaf k =>
    intro T F h hA
    simp only [check] at h
    split at h
    · rename_i c hc
      exact ⟨c, List.mem_of_getElem? hc, fals_sound c T F x hA h⟩
    · exact absurd h Bool.false_ne_true
  | node b t f iht ihf =>
    intro T F h hA
    simp only [check, Bool.and_eq_true] at h
    cases hb : x b
    · apply ihf T _ h.2
      refine ⟨hA.1, fun i hi => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
      rcases hi with hi | hi
      · exact hA.2 i hi
      · simp at hi; subst hi; exact hb
    · apply iht _ F h.1
      refine ⟨fun i hi => ?_, hA.2⟩
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
      rcases hi with hi | hi
      · exact hA.1 i hi
      · simp at hi; subst hi; exact hb

theorem unsat_of_check (cs : List Cons) (t : Tree) (h : check cs t 0 0 = true) (x : ℕ → Bool)
    (hx : ∀ c ∈ cs, c.Sat x) : False := by
  obtain ⟨c, hc, hn⟩ := check_sound cs x t 0 0 h ⟨by simp, by simp⟩
  exact hn (hx c hc)

end OMA.Cex
namespace OMA.Cex
def eaL : List ℕ := [0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 9, 9, 10, 10, 11, 12, 14, 14, 14, 15, 15, 16, 16, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 24, 26]
def ebL : List ℕ := [1, 11, 29, 8, 9, 3, 4, 28, 6, 8, 5, 13, 7, 11, 7, 8, 10, 12, 13, 12, 23, 29, 13, 15, 25, 29, 17, 22, 17, 18, 28, 21, 19, 28, 20, 27, 24, 25, 23, 24, 26, 27, 26, 25, 27]
def incL : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (6, 10, 11), (10, 12, 13), (8, 14, 15), (12, 14, 16), (3, 9, 15), (4, 17, 18), (16, 19, 20), (1, 13, 21), (17, 19, 22), (11, 18, 22), (23, 24, 25), (23, 26, 27), (28, 29, 30), (26, 28, 31), (29, 32, 33), (32, 34, 35), (34, 36, 37), (31, 38, 39), (27, 40, 41), (20, 38, 42), (36, 39, 43), (24, 37, 43), (40, 42, 44), (35, 41, 44), (7, 30, 33), (2, 21, 25)]
def cL : List Bool := [false, true, true, false, false, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true, true, false, true]
def hC : Cons := ⟨[], 9954676183385, 25229695905446⟩
def cutS1 : List ℕ := [328, 322895872, 474972160, 14282, 536872961, 536885811, 536887295, 205520896, 12800, 13150, 51380224, 268763136, 53657600, 536873451, 267911168, 508, 216170496, 14000]
def cutS2 : List ℕ := [328, 322895872, 536887039, 535805952, 13488, 536887295, 12800, 268763136, 508, 536872961, 536873451, 402636800, 53657600, 267911168, 13150, 14000, 474972160, 14282, 252, 536885811, 536886783, 205520896, 52609024, 51380224, 81952768, 216170496]
def cs1_0 : List Cons := [⟨[], 0, 7⟩,
  ⟨[], 3, 4⟩,
  ⟨[], 6, 1⟩,
  ⟨[], 5, 2⟩,
  ⟨[], 0, 25⟩,
  ⟨[], 9, 16⟩,
  ⟨[], 24, 1⟩,
  ⟨[], 17, 8⟩,
  ⟨[], 0, 224⟩,
  ⟨[], 96, 128⟩,
  ⟨[], 192, 32⟩,
  ⟨[], 160, 64⟩,
  ⟨[], 0, 800⟩,
  ⟨[], 288, 512⟩,
  ⟨[], 768, 32⟩,
  ⟨[], 544, 256⟩,
  ⟨[], 0, 3136⟩,
  ⟨[], 1088, 2048⟩,
  ⟨[], 3072, 64⟩,
  ⟨[], 2112, 1024⟩,
  ⟨[], 0, 13312⟩,
  ⟨[], 5120, 8192⟩,
  ⟨[], 12288, 1024⟩,
  ⟨[], 9216, 4096⟩,
  ⟨[], 0, 49408⟩,
  ⟨[], 16640, 32768⟩,
  ⟨[], 49152, 256⟩,
  ⟨[], 33024, 16384⟩,
  ⟨[], 0, 86016⟩,
  ⟨[], 20480, 65536⟩,
  ⟨[], 81920, 4096⟩,
  ⟨[], 69632, 16384⟩,
  ⟨[], 0, 33288⟩,
  ⟨[], 520, 32768⟩,
  ⟨[], 33280, 8⟩,
  ⟨[], 32776, 512⟩,
  ⟨[], 0, 393232⟩,
  ⟨[], 131088, 262144⟩,
  ⟨[], 393216, 16⟩,
  ⟨[], 262160, 131072⟩]
def cs1_1 : List Cons := [⟨[], 0, 1638400⟩,
  ⟨[], 589824, 1048576⟩,
  ⟨[], 1572864, 65536⟩,
  ⟨[], 1114112, 524288⟩,
  ⟨[], 0, 2105346⟩,
  ⟨[], 8194, 2097152⟩,
  ⟨[], 2105344, 2⟩,
  ⟨[], 2097154, 8192⟩,
  ⟨[], 0, 4849664⟩,
  ⟨[], 655360, 4194304⟩,
  ⟨[], 4718592, 131072⟩,
  ⟨[], 4325376, 524288⟩,
  ⟨[], 0, 4458496⟩,
  ⟨[], 264192, 4194304⟩,
  ⟨[], 4456448, 2048⟩,
  ⟨[], 4196352, 262144⟩,
  ⟨[], 0, 58720256⟩,
  ⟨[], 25165824, 33554432⟩,
  ⟨[], 50331648, 8388608⟩,
  ⟨[], 41943040, 16777216⟩,
  ⟨[], 0, 209715200⟩,
  ⟨[], 75497472, 134217728⟩,
  ⟨[], 201326592, 8388608⟩,
  ⟨[], 142606336, 67108864⟩,
  ⟨[], 0, 1879048192⟩,
  ⟨[], 805306368, 1073741824⟩,
  ⟨[], 1610612736, 268435456⟩,
  ⟨[], 1342177280, 536870912⟩,
  ⟨[], 0, 2483027968⟩,
  ⟨[], 335544320, 2147483648⟩,
  ⟨[], 2415919104, 67108864⟩,
  ⟨[], 2214592512, 268435456⟩,
  ⟨[], 0, 13421772800⟩,
  ⟨[], 4831838208, 8589934592⟩,
  ⟨[], 12884901888, 536870912⟩,
  ⟨[], 9126805504, 4294967296⟩,
  ⟨[], 0, 55834574848⟩,
  ⟨[], 21474836480, 34359738368⟩,
  ⟨[], 51539607552, 4294967296⟩,
  ⟨[], 38654705664, 17179869184⟩]
def cs1_2 : List Cons := [⟨[], 0, 223338299392⟩,
  ⟨[], 85899345920, 137438953472⟩,
  ⟨[], 206158430208, 17179869184⟩,
  ⟨[], 154618822656, 68719476736⟩,
  ⟨[], 0, 826781204480⟩,
  ⟨[], 277025390592, 549755813888⟩,
  ⟨[], 824633720832, 2147483648⟩,
  ⟨[], 551903297536, 274877906944⟩,
  ⟨[], 0, 3298669101056⟩,
  ⟨[], 1099645845504, 2199023255552⟩,
  ⟨[], 3298534883328, 134217728⟩,
  ⟨[], 2199157473280, 1099511627776⟩,
  ⟨[], 0, 4672925466624⟩,
  ⟨[], 274878955520, 4398046511104⟩,
  ⟨[], 4672924418048, 1048576⟩,
  ⟨[], 4398047559680, 274877906944⟩,
  ⟨[], 0, 9414568312832⟩,
  ⟨[], 618475290624, 8796093022208⟩,
  ⟨[], 9345848836096, 68719476736⟩,
  ⟨[], 8864812498944, 549755813888⟩,
  ⟨[], 0, 8933548752896⟩,
  ⟨[], 137455730688, 8796093022208⟩,
  ⟨[], 8933531975680, 16777216⟩,
  ⟨[], 8796109799424, 137438953472⟩,
  ⟨[], 0, 23089744183296⟩,
  ⟨[], 5497558138880, 17592186044416⟩,
  ⟨[], 21990232555520, 1099511627776⟩,
  ⟨[], 18691697672192, 4398046511104⟩,
  ⟨[], 0, 19825569038336⟩,
  ⟨[], 2233382993920, 17592186044416⟩,
  ⟨[], 19791209299968, 34359738368⟩,
  ⟨[], 17626545782784, 2199023255552⟩,
  ⟨[], 0, 9663676544⟩,
  ⟨[], 1073741952, 8589934592⟩,
  ⟨[], 9663676416, 128⟩,
  ⟨[], 8589934720, 1073741824⟩,
  ⟨[], 0, 35651588⟩,
  ⟨[], 2097156, 33554432⟩,
  ⟨[], 35651584, 4⟩,
  ⟨[], 33554436, 2097152⟩]
def cs1_3 : List Cons := [⟨[], 224, 0⟩,
  ⟨[], 800, 0⟩,
  ⟨[], 33288, 0⟩,
  ⟨[], 49408, 0⟩,
  ⟨[], 86016, 0⟩,
  ⟨[], 1638400, 0⟩,
  ⟨[], 4849664, 0⟩,
  ⟨[], 393232, 0⟩,
  ⟨[], 4458496, 0⟩,
  ⟨[], 3136, 0⟩,
  ⟨[], 13312, 0⟩,
  ⟨[], 2105346, 0⟩,
  ⟨[], 7, 0⟩,
  ⟨[], 35651588, 0⟩,
  ⟨[], 58720256, 0⟩,
  ⟨[], 8933548752896, 0⟩,
  ⟨[], 223338299392, 0⟩,
  ⟨[], 9414568312832, 0⟩,
  ⟨[], 826781204480, 0⟩,
  ⟨[], 4672925466624, 0⟩,
  ⟨[], 23089744183296, 0⟩,
  ⟨[], 19825569038336, 0⟩,
  ⟨[], 3298669101056, 0⟩,
  ⟨[], 209715200, 0⟩,
  ⟨[], 2483027968, 0⟩,
  ⟨[], 1879048192, 0⟩,
  ⟨[], 13421772800, 0⟩,
  ⟨[], 9663676544, 0⟩,
  ⟨[], 9954676183385, 25229695905446⟩,
  ⟨[49960, 35184372055295], 16424, 0⟩,
  ⟨[9895420100736, 25598273519615], 309321531520, 0⟩,
  ⟨[25357428195456, 14244326146047], 4417382252672, 0⟩,
  ⟨[6282041, 35184366861543], 1054753, 0⟩,
  ⟨[35659783, 35184369991673], 33562625, 0⟩,
  ⟨[40778847, 35184365392872], 34082888, 0⟩,
  ⟨[41943039, 35184364748928], 34603136, 0⟩,
  ⟨[25323261394944, 14293651161087], 4432540467200, 0⟩,
  ⟨[5113872, 35184367501311], 526352, 0⟩,
  ⟨[5165049, 35184367465607], 541825, 0⟩,
  ⟨[9569203912704, 26182120636415], 566952460288, 0⟩]
def cs1_4 : List Cons := [⟨[14763950208, 35174171541503], 4563402880, 0⟩,
  ⟨[9846741008384, 25630125064191], 292493983744, 0⟩,
  ⟨[35780415, 35184369929456], 33621040, 0⟩,
  ⟨[35173786714112, 17179869183], 6594494464, 0⟩,
  ⟨[131048, 35184372033695], 75912, 0⟩,
  ⟨[26150387580928, 9618377932799], 584393424896, 0⟩,
  ⟨[6257744, 35184366904319], 1073232, 0⟩]
def cs1 : List Cons := cs1_0 ++ cs1_1 ++ cs1_2 ++ cs1_3 ++ cs1_4

def cs2_0 : List Cons := [⟨[], 0, 7⟩,
  ⟨[], 3, 4⟩,
  ⟨[], 6, 1⟩,
  ⟨[], 5, 2⟩,
  ⟨[], 0, 25⟩,
  ⟨[], 9, 16⟩,
  ⟨[], 24, 1⟩,
  ⟨[], 17, 8⟩,
  ⟨[], 0, 224⟩,
  ⟨[], 96, 128⟩,
  ⟨[], 192, 32⟩,
  ⟨[], 160, 64⟩,
  ⟨[], 0, 800⟩,
  ⟨[], 288, 512⟩,
  ⟨[], 768, 32⟩,
  ⟨[], 544, 256⟩,
  ⟨[], 0, 3136⟩,
  ⟨[], 1088, 2048⟩,
  ⟨[], 3072, 64⟩,
  ⟨[], 2112, 1024⟩,
  ⟨[], 0, 13312⟩,
  ⟨[], 5120, 8192⟩,
  ⟨[], 12288, 1024⟩,
  ⟨[], 9216, 4096⟩,
  ⟨[], 0, 49408⟩,
  ⟨[], 16640, 32768⟩,
  ⟨[], 49152, 256⟩,
  ⟨[], 33024, 16384⟩,
  ⟨[], 0, 86016⟩,
  ⟨[], 20480, 65536⟩,
  ⟨[], 81920, 4096⟩,
  ⟨[], 69632, 16384⟩,
  ⟨[], 0, 33288⟩,
  ⟨[], 520, 32768⟩,
  ⟨[], 33280, 8⟩,
  ⟨[], 32776, 512⟩,
  ⟨[], 0, 393232⟩,
  ⟨[], 131088, 262144⟩,
  ⟨[], 393216, 16⟩,
  ⟨[], 262160, 131072⟩]
def cs2_1 : List Cons := [⟨[], 0, 1638400⟩,
  ⟨[], 589824, 1048576⟩,
  ⟨[], 1572864, 65536⟩,
  ⟨[], 1114112, 524288⟩,
  ⟨[], 0, 2105346⟩,
  ⟨[], 8194, 2097152⟩,
  ⟨[], 2105344, 2⟩,
  ⟨[], 2097154, 8192⟩,
  ⟨[], 0, 4849664⟩,
  ⟨[], 655360, 4194304⟩,
  ⟨[], 4718592, 131072⟩,
  ⟨[], 4325376, 524288⟩,
  ⟨[], 0, 4458496⟩,
  ⟨[], 264192, 4194304⟩,
  ⟨[], 4456448, 2048⟩,
  ⟨[], 4196352, 262144⟩,
  ⟨[], 0, 58720256⟩,
  ⟨[], 25165824, 33554432⟩,
  ⟨[], 50331648, 8388608⟩,
  ⟨[], 41943040, 16777216⟩,
  ⟨[], 0, 209715200⟩,
  ⟨[], 75497472, 134217728⟩,
  ⟨[], 201326592, 8388608⟩,
  ⟨[], 142606336, 67108864⟩,
  ⟨[], 0, 1879048192⟩,
  ⟨[], 805306368, 1073741824⟩,
  ⟨[], 1610612736, 268435456⟩,
  ⟨[], 1342177280, 536870912⟩,
  ⟨[], 0, 2483027968⟩,
  ⟨[], 335544320, 2147483648⟩,
  ⟨[], 2415919104, 67108864⟩,
  ⟨[], 2214592512, 268435456⟩,
  ⟨[], 0, 13421772800⟩,
  ⟨[], 4831838208, 8589934592⟩,
  ⟨[], 12884901888, 536870912⟩,
  ⟨[], 9126805504, 4294967296⟩,
  ⟨[], 0, 55834574848⟩,
  ⟨[], 21474836480, 34359738368⟩,
  ⟨[], 51539607552, 4294967296⟩,
  ⟨[], 38654705664, 17179869184⟩]
def cs2_2 : List Cons := [⟨[], 0, 223338299392⟩,
  ⟨[], 85899345920, 137438953472⟩,
  ⟨[], 206158430208, 17179869184⟩,
  ⟨[], 154618822656, 68719476736⟩,
  ⟨[], 0, 826781204480⟩,
  ⟨[], 277025390592, 549755813888⟩,
  ⟨[], 824633720832, 2147483648⟩,
  ⟨[], 551903297536, 274877906944⟩,
  ⟨[], 0, 3298669101056⟩,
  ⟨[], 1099645845504, 2199023255552⟩,
  ⟨[], 3298534883328, 134217728⟩,
  ⟨[], 2199157473280, 1099511627776⟩,
  ⟨[], 0, 4672925466624⟩,
  ⟨[], 274878955520, 4398046511104⟩,
  ⟨[], 4672924418048, 1048576⟩,
  ⟨[], 4398047559680, 274877906944⟩,
  ⟨[], 0, 9414568312832⟩,
  ⟨[], 618475290624, 8796093022208⟩,
  ⟨[], 9345848836096, 68719476736⟩,
  ⟨[], 8864812498944, 549755813888⟩,
  ⟨[], 0, 8933548752896⟩,
  ⟨[], 137455730688, 8796093022208⟩,
  ⟨[], 8933531975680, 16777216⟩,
  ⟨[], 8796109799424, 137438953472⟩,
  ⟨[], 0, 23089744183296⟩,
  ⟨[], 5497558138880, 17592186044416⟩,
  ⟨[], 21990232555520, 1099511627776⟩,
  ⟨[], 18691697672192, 4398046511104⟩,
  ⟨[], 0, 19825569038336⟩,
  ⟨[], 2233382993920, 17592186044416⟩,
  ⟨[], 19791209299968, 34359738368⟩,
  ⟨[], 17626545782784, 2199023255552⟩,
  ⟨[], 0, 9663676544⟩,
  ⟨[], 1073741952, 8589934592⟩,
  ⟨[], 9663676416, 128⟩,
  ⟨[], 8589934720, 1073741824⟩,
  ⟨[], 0, 35651588⟩,
  ⟨[], 2097156, 33554432⟩,
  ⟨[], 35651584, 4⟩,
  ⟨[], 33554436, 2097152⟩]
def cs2_3 : List Cons := [⟨[], 9954676183385, 25229695905446⟩,
  ⟨[], 224, 0⟩,
  ⟨[], 3136, 0⟩,
  ⟨[], 800, 0⟩,
  ⟨[], 49408, 0⟩,
  ⟨[], 13312, 0⟩,
  ⟨[], 86016, 0⟩,
  ⟨[], 1638400, 0⟩,
  ⟨[], 4672925466624, 0⟩,
  ⟨[], 2105346, 0⟩,
  ⟨[], 35651588, 0⟩,
  ⟨[], 4849664, 0⟩,
  ⟨[], 4458496, 0⟩,
  ⟨[], 58720256, 0⟩,
  ⟨[], 209715200, 0⟩,
  ⟨[], 1879048192, 0⟩,
  ⟨[], 9663676544, 0⟩,
  ⟨[], 2483027968, 0⟩,
  ⟨[], 826781204480, 0⟩,
  ⟨[], 3298669101056, 0⟩,
  ⟨[], 23089744183296, 0⟩,
  ⟨[], 9414568312832, 0⟩,
  ⟨[], 8933548752896, 0⟩,
  ⟨[], 31, 0⟩,
  ⟨[], 33305, 0⟩,
  ⟨[], 393241, 0⟩,
  ⟨[], 64961380352, 0⟩,
  ⟨[], 261993005056, 0⟩,
  ⟨[], 19847043874816, 0⟩,
  ⟨[49960, 35184372055295], 16424, 0⟩,
  ⟨[9895420100736, 25598273519615], 309321531520, 0⟩,
  ⟨[41943039, 35184364782216], 34636424, 0⟩,
  ⟨[35184364748928, 223380242431], 223372902528, 0⟩,
  ⟨[6257728, 35184367297535], 1466432, 0⟩,
  ⟨[41943039, 35184364748928], 34603136, 0⟩,
  ⟨[5113872, 35184367501311], 526352, 0⟩,
  ⟨[14763950208, 35174171541503], 4563402880, 0⟩,
  ⟨[131048, 35184372033695], 75912, 0⟩,
  ⟨[35659783, 35184369991673], 33562625, 0⟩,
  ⟨[35780415, 35184369929456], 33621040, 0⟩]
def cs2_4 : List Cons := [⟨[35184364748928, 19825610981375], 19825603641472, 0⟩,
  ⟨[9846741008384, 25630125064191], 292493983744, 0⟩,
  ⟨[35173786714112, 17179869183], 6594494464, 0⟩,
  ⟨[5165049, 35184367465607], 541825, 0⟩,
  ⟨[6257744, 35184366904319], 1073232, 0⟩,
  ⟨[25357428195456, 14244326146047], 4417382252672, 0⟩,
  ⟨[6282041, 35184366861543], 1054753, 0⟩,
  ⟨[131040, 35184372066975], 109184, 0⟩,
  ⟨[40778847, 35184365392872], 34082888, 0⟩,
  ⟨[41943039, 35184365142160], 34996368, 0⟩,
  ⟨[25323261394944, 14293651161087], 4432540467200, 0⟩,
  ⟨[9829561139200, 25836283494399], 481472544768, 0⟩,
  ⟨[9569203912704, 26182120636415], 566952460288, 0⟩,
  ⟨[26116027842560, 29409587232767], 20341242986496, 0⟩,
  ⟨[26150387580928, 9618377932799], 584393424896, 0⟩]
def cs2 : List Cons := cs2_0 ++ cs2_1 ++ cs2_2 ++ cs2_3 ++ cs2_4

def tr1 : Tree := (.node 0 (.node 1 (.node 2 (.leaf 0) (.node 3 (.node 4 (.leaf 4) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 157)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127))) (.leaf 119)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133))) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.node 20 (.node 19 (.leaf 40) (.node 17 (.node 18 (.node 22 (.leaf 52) (.leaf 50)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127)))) (.leaf 166)) (.leaf 119)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 157)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127))) (.leaf 119)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120))))) (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 164))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 125))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 126))) (.leaf 38))) (.leaf 119)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 133))) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120)))) (.leaf 6)))) (.node 2 (.node 3 (.node 4 (.leaf 4) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 131)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 155) (.node 24 (.leaf 59) (.leaf 134)))) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127)))) (.leaf 47)) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 131)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 131)))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 157)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127)))) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 162)) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120))))) (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 164))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 128))) (.node 18 (.node 22 (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 155) (.node 24 (.leaf 59) (.leaf 134)))) (.leaf 49)) (.leaf 55)) (.leaf 38)))) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 125))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 126))) (.leaf 38)))) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 131)))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 19 (.node 20 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38)))) (.leaf 154))) (.leaf 47)) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120)))) (.leaf 6))) (.leaf 2))) (.node 1 (.node 2 (.node 3 (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.leaf 116) (.leaf 153)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22)))) (.node 11 (.node 19 (.node 12 (.node 13 (.node 16 (.node 20 (.leaf 40) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38))) (.leaf 118)))) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 158)) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.leaf 116) (.leaf 153)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 124)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 123))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 153)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 20 (.node 19 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 50))) (.node 18 (.node 22 (.leaf 49) (.leaf 55)) (.leaf 38)))) (.leaf 152)) (.leaf 118))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 125))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 126))) (.leaf 38))) (.leaf 118)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120)))) (.leaf 7)) (.node 4 (.leaf 5) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 164))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 157)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127))) (.leaf 118))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.node 23 (.node 24 (.leaf 56) (.node 26 (.node 27 (.leaf 60) (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 147))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 135))) (.node 37 (.node 43 (.node 39 (.node 38 (.node 42 (.leaf 92) (.node 40 (.leaf 156) (.node 41 (.leaf 89) (.leaf 142)))) (.leaf 85)) (.leaf 97)) (.leaf 103)) (.leaf 82)))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 159)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136))) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.node 32 (.leaf 72) (.leaf 160)) (.leaf 115)) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 145))) (.leaf 70)))) (.node 27 (.node 28 (.node 31 (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 147))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 38 (.node 39 (.leaf 84) (.node 42 (.leaf 92) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 98))) (.node 37 (.node 43 (.leaf 97) (.leaf 103)) (.leaf 82))))) (.leaf 150))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 159)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136))) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66))) (.leaf 71)) (.node 31 (.leaf 69) (.leaf 144))) (.leaf 62)))) (.node 24 (.node 26 (.node 27 (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 147))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.node 39 (.leaf 96) (.node 38 (.leaf 87) (.leaf 138))) (.leaf 102))) (.node 37 (.node 43 (.leaf 100) (.node 39 (.leaf 99) (.leaf 137))) (.leaf 82)))) (.node 35 (.node 42 (.node 38 (.leaf 92) (.node 39 (.leaf 85) (.leaf 138))) (.leaf 151)) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.node 32 (.leaf 72) (.leaf 160)) (.leaf 115)) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 145))) (.leaf 70))) (.leaf 63)) (.node 27 (.leaf 61) (.leaf 143))) (.leaf 57))) (.leaf 43)) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127))) (.leaf 118)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 130))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 122))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 153)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.leaf 40) (.node 23 (.node 24 (.leaf 56) (.node 26 (.node 27 (.leaf 60) (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.leaf 163) (.node 35 (.leaf 77) (.node 36 (.leaf 163) (.node 37 (.leaf 81) (.leaf 136)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.leaf 146))) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.leaf 112) (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 135))) (.node 37 (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 139))) (.leaf 97)) (.leaf 103)) (.leaf 82)))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 159)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136))) (.leaf 78))) (.leaf 74))) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 145))) (.leaf 70)))) (.node 27 (.node 28 (.node 31 (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 135))) (.node 37 (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 139))) (.leaf 97)) (.leaf 103)) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 159)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.leaf 146))) (.leaf 66))) (.leaf 71)) (.node 31 (.leaf 69) (.leaf 144))) (.leaf 62)))) (.node 24 (.node 26 (.node 27 (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.node 39 (.leaf 96) (.node 38 (.leaf 87) (.leaf 138))) (.leaf 102))) (.node 37 (.node 43 (.leaf 100) (.node 39 (.leaf 99) (.leaf 137))) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.node 36 (.node 37 (.node 43 (.leaf 100) (.node 39 (.node 38 (.node 42 (.node 40 (.node 41 (.leaf 88) (.node 44 (.leaf 104) (.leaf 141))) (.node 41 (.node 44 (.leaf 148) (.leaf 107)) (.leaf 90))) (.leaf 95)) (.leaf 85)) (.leaf 98))) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.leaf 146))) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.leaf 112) (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 139))) (.leaf 165))) (.node 35 (.node 36 (.node 37 (.node 43 (.leaf 100) (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 139))) (.leaf 98))) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 136))) (.leaf 78))) (.leaf 74))) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 145))) (.leaf 70))) (.leaf 63)) (.node 27 (.leaf 61) (.leaf 143))) (.leaf 57)))) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 127))) (.leaf 118))) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 129))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 121))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 120)))))) (.leaf 3)) (.node 2 (.leaf 1) (.leaf 132))))
def tr2 : Tree := (.node 0 (.node 1 (.node 2 (.leaf 0) (.node 3 (.node 4 (.leaf 4) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 155)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.node 22 (.leaf 53) (.leaf 132)))) (.leaf 119)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.node 20 (.node 19 (.leaf 40) (.node 17 (.node 18 (.node 22 (.leaf 52) (.leaf 50)) (.leaf 39)) (.node 18 (.leaf 37) (.node 22 (.leaf 49) (.leaf 54))))) (.leaf 164)) (.leaf 119)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 155)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.node 22 (.leaf 53) (.leaf 132)))) (.leaf 119)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121))))) (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 157))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26)))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 157))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38))) (.leaf 119)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122))) (.leaf 26)))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38))) (.leaf 119)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.leaf 117) (.leaf 130))) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121)))) (.leaf 6)))) (.node 2 (.node 3 (.node 4 (.leaf 4) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 129)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 154) (.node 24 (.leaf 59) (.leaf 133)))) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.node 22 (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 154) (.node 24 (.leaf 59) (.leaf 133)))) (.leaf 49)) (.leaf 54))))) (.leaf 47)) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 129)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 129)))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 155)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.node 22 (.leaf 53) (.leaf 132))))) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 159)) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121))))) (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 157))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 132))) (.node 18 (.node 22 (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 151) (.node 24 (.leaf 59) (.leaf 133)))) (.leaf 49)) (.leaf 55)) (.leaf 38)))) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38)))) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26)))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 157))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 132))) (.node 18 (.node 22 (.node 19 (.node 20 (.leaf 40) (.node 23 (.leaf 154) (.node 24 (.leaf 59) (.leaf 133)))) (.leaf 49)) (.leaf 55)) (.leaf 38)))) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38)))) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 129)))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 19 (.node 20 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38)))) (.leaf 168))) (.leaf 47)) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122))) (.leaf 26)))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 129)))) (.node 13 (.node 16 (.node 21 (.node 25 (.leaf 116) (.node 19 (.node 20 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38)))) (.leaf 168))) (.leaf 47)) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121)))) (.leaf 6))) (.leaf 2))) (.node 1 (.node 2 (.node 3 (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.leaf 116) (.leaf 158)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22)))) (.node 11 (.node 19 (.node 12 (.node 13 (.node 16 (.node 20 (.leaf 40) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38))) (.leaf 118)))) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 163)) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.node 25 (.leaf 116) (.leaf 158)) (.leaf 46)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 158)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 20 (.node 19 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 50))) (.node 18 (.node 22 (.leaf 49) (.leaf 55)) (.leaf 38)))) (.leaf 166)) (.leaf 118))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38))) (.leaf 118)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121)))) (.leaf 7)) (.node 4 (.leaf 5) (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 144))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.leaf 157))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.node 19 (.leaf 48) (.leaf 155)) (.leaf 55)) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 145))) (.leaf 118))) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.node 23 (.node 24 (.leaf 56) (.node 26 (.node 27 (.leaf 60) (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 136))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 142))) (.node 37 (.node 43 (.node 39 (.node 38 (.node 42 (.leaf 92) (.node 40 (.leaf 170) (.node 41 (.leaf 89) (.leaf 139)))) (.leaf 85)) (.leaf 97)) (.leaf 103)) (.leaf 82)))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 172)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.node 43 (.leaf 101) (.leaf 142)))) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.node 32 (.leaf 72) (.leaf 156)) (.leaf 115)) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 135))) (.leaf 70)))) (.node 27 (.node 28 (.node 31 (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 136))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 38 (.node 39 (.leaf 84) (.node 42 (.leaf 92) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 98))) (.node 37 (.node 43 (.leaf 97) (.leaf 103)) (.leaf 82))))) (.leaf 150))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 172)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.node 43 (.leaf 101) (.leaf 142)))) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66))) (.leaf 71)) (.node 31 (.leaf 69) (.leaf 137))) (.leaf 62)))) (.node 24 (.node 26 (.node 27 (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.leaf 113) (.leaf 136))) (.node 30 (.node 33 (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.node 39 (.leaf 96) (.node 38 (.leaf 87) (.leaf 138))) (.leaf 102))) (.node 37 (.node 43 (.leaf 100) (.node 39 (.leaf 99) (.leaf 141))) (.leaf 82)))) (.node 35 (.node 42 (.node 38 (.leaf 92) (.node 39 (.leaf 85) (.leaf 138))) (.leaf 165)) (.leaf 78))) (.leaf 73)) (.leaf 115)) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.node 32 (.leaf 72) (.leaf 156)) (.leaf 115)) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 135))) (.leaf 70))) (.leaf 63)) (.node 27 (.leaf 61) (.leaf 134))) (.leaf 57))) (.leaf 43)) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 145))) (.leaf 118)))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 25)) (.leaf 35)) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.leaf 33) (.leaf 144))) (.node 9 (.node 15 (.node 14 (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.node 25 (.leaf 116) (.leaf 158)) (.leaf 46)))) (.node 13 (.node 16 (.node 21 (.leaf 44) (.node 25 (.node 17 (.node 18 (.node 22 (.leaf 52) (.node 19 (.node 20 (.leaf 40) (.node 23 (.node 24 (.leaf 56) (.node 26 (.node 27 (.leaf 60) (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.leaf 162) (.node 35 (.leaf 77) (.node 36 (.leaf 162) (.node 37 (.leaf 81) (.leaf 147)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.node 34 (.leaf 162) (.node 35 (.leaf 77) (.leaf 146))))) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.leaf 112) (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 142))) (.node 37 (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 97)) (.leaf 103)) (.leaf 82)))) (.node 35 (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 172)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.node 43 (.leaf 101) (.leaf 142)))) (.leaf 78))) (.leaf 74))) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 135))) (.leaf 70)))) (.node 27 (.node 28 (.node 31 (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 142))) (.node 37 (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 97)) (.leaf 103)) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.node 36 (.node 37 (.node 43 (.node 39 (.leaf 96) (.leaf 172)) (.leaf 103)) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 147)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.leaf 101) (.leaf 142))) (.node 37 (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 97)) (.leaf 103)) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.leaf 146))))) (.leaf 66))) (.leaf 71)) (.node 31 (.leaf 69) (.leaf 137))) (.leaf 62)))) (.node 24 (.node 26 (.node 27 (.node 28 (.node 31 (.leaf 68) (.node 29 (.node 30 (.leaf 64) (.node 33 (.node 32 (.leaf 72) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.node 39 (.leaf 96) (.node 38 (.leaf 87) (.leaf 138))) (.leaf 102))) (.node 37 (.node 43 (.leaf 100) (.node 39 (.leaf 99) (.leaf 141))) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.node 36 (.node 37 (.node 43 (.leaf 100) (.node 39 (.node 38 (.node 42 (.node 40 (.node 41 (.leaf 88) (.node 44 (.leaf 104) (.leaf 148))) (.node 41 (.node 44 (.leaf 120) (.leaf 107)) (.leaf 90))) (.leaf 95)) (.leaf 85)) (.leaf 98))) (.leaf 83)) (.node 37 (.leaf 81) (.leaf 147)))))) (.leaf 114))) (.node 30 (.node 33 (.leaf 112) (.node 32 (.leaf 75) (.node 34 (.node 35 (.node 36 (.node 37 (.leaf 80) (.node 43 (.node 39 (.leaf 96) (.node 38 (.leaf 87) (.leaf 138))) (.leaf 102))) (.node 37 (.node 43 (.leaf 100) (.node 39 (.leaf 99) (.leaf 141))) (.leaf 82))) (.leaf 79)) (.node 35 (.leaf 77) (.leaf 146))))) (.leaf 66)))) (.node 31 (.node 29 (.node 30 (.node 33 (.leaf 112) (.node 32 (.node 34 (.node 35 (.leaf 76) (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 174))) (.node 35 (.node 36 (.node 37 (.node 43 (.leaf 100) (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 98))) (.leaf 83)) (.node 37 (.leaf 81) (.node 43 (.node 39 (.node 38 (.leaf 84) (.node 42 (.leaf 93) (.leaf 128))) (.leaf 97)) (.leaf 102)))) (.leaf 78))) (.leaf 74))) (.leaf 67)) (.node 30 (.leaf 65) (.leaf 135))) (.leaf 70))) (.leaf 63)) (.node 27 (.leaf 61) (.leaf 134))) (.leaf 57)))) (.leaf 50))) (.leaf 39)) (.node 18 (.leaf 37) (.leaf 145))) (.leaf 118))) (.leaf 31)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122))) (.leaf 25)) (.leaf 35)) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.node 14 (.leaf 24) (.leaf 149)) (.leaf 35)) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121)))))) (.leaf 3)) (.node 2 (.leaf 1) (.node 3 (.node 4 (.node 5 (.node 6 (.node 7 (.leaf 8) (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 129)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.node 21 (.node 25 (.node 19 (.node 20 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 48) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.leaf 51)) (.leaf 38)))) (.leaf 163)) (.leaf 119)) (.leaf 47)) (.leaf 30)) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14)))) (.node 7 (.node 8 (.node 9 (.leaf 12) (.node 15 (.node 14 (.leaf 24) (.node 10 (.node 11 (.node 12 (.node 13 (.leaf 20) (.node 16 (.node 21 (.leaf 45) (.leaf 129)) (.leaf 30))) (.node 13 (.node 16 (.leaf 29) (.leaf 126)) (.leaf 22))) (.leaf 19)) (.node 11 (.leaf 17) (.leaf 122)))) (.leaf 34))) (.node 9 (.node 15 (.leaf 32) (.node 14 (.leaf 27) (.leaf 124))) (.leaf 14))) (.leaf 10))) (.node 6 (.node 7 (.node 8 (.node 9 (.node 15 (.leaf 32) (.node 14 (.node 10 (.node 11 (.leaf 16) (.node 12 (.node 13 (.leaf 20) (.node 16 (.leaf 28) (.node 21 (.leaf 45) (.leaf 129)))) (.node 13 (.node 16 (.node 21 (.node 25 (.node 20 (.node 19 (.leaf 40) (.node 17 (.node 18 (.leaf 36) (.node 22 (.leaf 53) (.leaf 50))) (.node 18 (.node 22 (.leaf 49) (.leaf 55)) (.leaf 38)))) (.leaf 166)) (.leaf 119)) (.leaf 47)) (.leaf 31)) (.leaf 22)))) (.node 11 (.node 12 (.node 13 (.node 16 (.leaf 28) (.node 21 (.node 25 (.node 17 (.node 18 (.leaf 36) (.node 22 (.node 19 (.leaf 48) (.node 20 (.leaf 41) (.leaf 127))) (.leaf 54))) (.node 18 (.node 22 (.leaf 52) (.node 19 (.leaf 51) (.leaf 131))) (.leaf 38))) (.leaf 119)) (.leaf 47))) (.leaf 23)) (.node 13 (.leaf 21) (.leaf 125))) (.leaf 18))) (.leaf 26))) (.leaf 15)) (.node 9 (.leaf 13) (.leaf 123))) (.leaf 11)) (.node 7 (.leaf 9) (.leaf 121)))) (.leaf 7)) (.node 4 (.leaf 5) (.leaf 143))))))
def cPar : List ℕ := [11, 1, 2, 2, 13, 4, 8, 6, 3, 12, 7, 5, 10, 9, 29, 22, 17, 15, 16, 19, 25, 24, 27, 21, 20, 14, 23, 26, 18, 0]
-- C root 2

end OMA.Cex
namespace OMA.Cex
open OMA.S_mo_332183

def ea (k : ℕ) : Fin 30 := ⟨eaL.getD k 0 % 30, Nat.mod_lt _ (by decide)⟩
def eb (k : ℕ) : Fin 30 := ⟨ebL.getD k 0 % 30, Nat.mod_lt _ (by decide)⟩

def EAb (f : ℕ → Bool) (a b : Fin 30) : Prop :=
  ∃ k < 45, f k = true ∧ ((ea k = a ∧ eb k = b) ∨ (ea k = b ∧ eb k = a))

instance (f : ℕ → Bool) : DecidableRel (EAb f) := fun a b => by unfold EAb; infer_instance

theorem EAb_symm {f : ℕ → Bool} {a b : Fin 30} (h : EAb f a b) : EAb f b a := by
  obtain ⟨k, hk, hf, h⟩ := h
  exact ⟨k, hk, hf, h.symm⟩

theorem ea_ne_eb : ∀ k < 45, ea k ≠ eb k := by decide

def G : SimpleGraph (Fin 30) where
  Adj := EAb (fun _ => true)
  symm := ⟨fun _ _ h => EAb_symm h⟩
  loopless := ⟨fun a h => by
    obtain ⟨k, hk, -, h⟩ := h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ea_ne_eb k hk (h1.trans h2.symm)⟩

instance : DecidableRel G.Adj := fun a b => by
  show Decidable (EAb (fun _ => true) a b); infer_instance

def ii (v : Fin 30) : ℕ := (incL.getD v.val (0, 0, 0)).1
def jj (v : Fin 30) : ℕ := (incL.getD v.val (0, 0, 0)).2.1
def ll (v : Fin 30) : ℕ := (incL.getD v.val (0, 0, 0)).2.2
def oo (k : ℕ) (v : Fin 30) : Fin 30 := if ea k = v then eb k else ea k

def Inc (k : ℕ) (v : Fin 30) : Prop := ea k = v ∨ eb k = v

theorem incData : ∀ v : Fin 30, ii v < 45 ∧ jj v < 45 ∧ ll v < 45 ∧
    Inc (ii v) v ∧ Inc (jj v) v ∧ Inc (ll v) v ∧
    oo (ii v) v ≠ oo (jj v) v ∧ oo (ii v) v ≠ oo (ll v) v ∧ oo (jj v) v ≠ oo (ll v) v ∧
    ∀ k < 45, Inc k v → k = ii v ∨ k = jj v ∨ k = ll v := by
  unfold Inc; decide

theorem ends_oo {k : ℕ} {v : Fin 30} (h : Inc k v) :
    (ea k = v ∧ eb k = oo k v) ∨ (ea k = oo k v ∧ eb k = v) := by
  unfold oo Inc at *
  by_cases he : ea k = v
  · simp [he]
  · rw [if_neg he]; right; exact ⟨rfl, h.resolve_left he⟩

theorem oo_of_ends {k : ℕ} {v w : Fin 30} (h : (ea k = v ∧ eb k = w) ∨ (ea k = w ∧ eb k = v)) :
    Inc k v ∧ w = oo k v := by
  unfold oo Inc
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · refine ⟨Or.inr h2, ?_⟩
    by_cases he : ea k = v
    · simp only [he, if_true]; rw [← h1, he, h2]
    · rw [if_neg he]; exact h1.symm

theorem EAb_iff (f : ℕ → Bool) (v w : Fin 30) : EAb f v w ↔
    (f (ii v) = true ∧ w = oo (ii v) v) ∨ (f (jj v) = true ∧ w = oo (jj v) v) ∨
      (f (ll v) = true ∧ w = oo (ll v) v) := by
  obtain ⟨hi, hj, hl, hii, hjj, hll, -, -, -, hall⟩ := incData v
  constructor
  · rintro ⟨k, hk, hf, h⟩
    obtain ⟨hinc, hw⟩ := oo_of_ends h
    rcases hall k hk hinc with rfl | rfl | rfl
    · exact Or.inl ⟨hf, hw⟩
    · exact Or.inr (Or.inl ⟨hf, hw⟩)
    · exact Or.inr (Or.inr ⟨hf, hw⟩)
  · rintro (⟨hf, rfl⟩ | ⟨hf, rfl⟩ | ⟨hf, rfl⟩)
    · exact ⟨_, hi, hf, ends_oo hii⟩
    · exact ⟨_, hj, hf, ends_oo hjj⟩
    · exact ⟨_, hl, hf, ends_oo hll⟩

theorem ncard_EAb (f : ℕ → Bool) (v : Fin 30) :
    {w | EAb f v w}.ncard = (f (ii v)).toNat + (f (jj v)).toNat + (f (ll v)).toNat := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := incData v
  have : {w | EAb f v w} = {w | (f (ii v) = true ∧ w = oo (ii v) v) ∨ (f (jj v) = true ∧ w = oo (jj v) v) ∨
      (f (ll v) = true ∧ w = oo (ll v) v)} := by
    ext w; exact EAb_iff f v w
  rw [this]
  cases f (ii v) <;> cases f (jj v) <;> cases f (ll v) <;> simp
  all_goals simp only [Set.ofPred_or, Set.ofPred_eq_eq_singleton, Set.singleton_union]
  all_goals first
    | rw [Set.ncard_pair (by assumption)]
    | (rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_pair h3])

end OMA.Cex
namespace OMA.Cex
open OMA.S_mo_332183

noncomputable def xD (D : G.Subgraph) : ℕ → Bool :=
  fun k => @decide (D.Adj (ea k) (eb k)) (Classical.propDecidable _)

theorem sub_adj_iff (D : G.Subgraph) (v w : Fin 30) : D.Adj v w ↔ EAb (xD D) v w := by
  constructor
  · intro h
    obtain ⟨k, hk, -, he⟩ := (D.adj_sub h : EAb _ v w)
    refine ⟨k, hk, ?_, he⟩
    simp only [xD, decide_eq_true_eq]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h
    · rw [h1, h2]; exact h.symm
  · rintro ⟨k, hk, hx, he⟩
    simp only [xD, decide_eq_true_eq] at hx
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hx; exact hx
    · rw [h1, h2] at hx; exact hx.symm

theorem coe_nbr_ncard (D : G.Subgraph) (v : Fin 30) (hv : v ∈ D.verts) :
    (D.coe.neighborSet ⟨v, hv⟩).ncard = {w | D.Adj v w}.ncard := by
  have : {w | D.Adj v w} = Subtype.val '' (D.coe.neighborSet ⟨v, hv⟩) := by
    ext w; constructor
    · intro h; exact ⟨⟨w, D.edge_vert h.symm⟩, h, rfl⟩
    · rintro ⟨⟨w', hw'⟩, h, rfl⟩; exact h
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]

def cnt (x : ℕ → Bool) (v : Fin 30) : ℕ := (x (ii v)).toNat + (x (jj v)).toNat + (x (ll v)).toNat

def inD (x : ℕ → Bool) (v : Fin 30) : Prop := x (ii v) = true ∨ x (jj v) = true ∨ x (ll v) = true

theorem inD_iff_cnt (x : ℕ → Bool) (v : Fin 30) : inD x v ↔ cnt x v ≠ 0 := by
  unfold inD cnt
  cases x (ii v) <;> cases x (jj v) <;> cases x (ll v) <;> simp

theorem ncard_sub (D : G.Subgraph) (v : Fin 30) : {w | D.Adj v w}.ncard = cnt (xD D) v := by
  have : {w | D.Adj v w} = {w | EAb (xD D) v w} := by ext w; exact sub_adj_iff D v w
  rw [this, ncard_EAb]; rfl

theorem circ_deg (D : G.Subgraph) (hD : IsCircuit D) (v : Fin 30) :
    (v ∈ D.verts → cnt (xD D) v = 2) ∧ (v ∉ D.verts → cnt (xD D) v = 0) := by
  constructor
  · intro hv
    have := hD.2 ⟨v, hv⟩
    rw [coe_nbr_ncard, ncard_sub] at this
    exact this
  · intro hv
    rw [← ncard_sub]
    have : {w | D.Adj v w} = ∅ := by
      ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hv (D.edge_vert h)
    rw [this, Set.ncard_empty]

theorem circ_inD (D : G.Subgraph) (hD : IsCircuit D) (v : Fin 30) : v ∈ D.verts ↔ inD (xD D) v := by
  rw [inD_iff_cnt]
  constructor
  · intro hv; rw [(circ_deg D hD v).1 hv]; decide
  · intro h; by_contra hv; exact h ((circ_deg D hD v).2 hv)

theorem circ_cnt (D : G.Subgraph) (hD : IsCircuit D) (v : Fin 30) :
    cnt (xD D) v = 0 ∨ cnt (xD D) v = 2 := by
  by_cases hv : v ∈ D.verts
  · exact Or.inr ((circ_deg D hD v).1 hv)
  · exact Or.inl ((circ_deg D hD v).2 hv)

theorem cross {W : Type*} (K : SimpleGraph W) (P : W → Prop) {a b : W} (h : K.Reachable a b)
    (ha : P a) (hb : ¬ P b) : ∃ p q, K.Adj p q ∧ P p ∧ ¬ P q := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact absurd ha hb
  | cons hadj w ih =>
    rename_i u v x
    by_cases hP : P v
    · exact ih hP hb
    · exact ⟨_, _, hadj, ha, hP⟩

def CutF (x : ℕ → Bool) : Prop :=
  ∀ S i j : ℕ, i < 45 → j < 45 → x i = true → x j = true →
    (S.testBit (ea i) = true ∨ S.testBit (eb i) = true) →
    (S.testBit (ea j) = false ∨ S.testBit (eb j) = false) →
    ∃ k < 45, x k = true ∧ S.testBit (ea k) ≠ S.testBit (eb k)

theorem xD_adj {D : G.Subgraph} {k : ℕ} (h : xD D k = true) : D.Adj (ea k) (eb k) := by
  simpa [xD] using h

theorem circ_cut (D : G.Subgraph) (hD : IsCircuit D) : CutF (xD D) := by
  intro S i j hi hj hxi hxj hSi hSj
  have ai := xD_adj hxi
  have aj := xD_adj hxj
  obtain ⟨a, haD, haS⟩ : ∃ a, a ∈ D.verts ∧ S.testBit a = true := by
    rcases hSi with h | h
    · exact ⟨_, D.edge_vert ai, h⟩
    · exact ⟨_, D.edge_vert ai.symm, h⟩
  obtain ⟨b, hbD, hbS⟩ : ∃ b, b ∈ D.verts ∧ S.testBit b = false := by
    rcases hSj with h | h
    · exact ⟨_, D.edge_vert aj, h⟩
    · exact ⟨_, D.edge_vert aj.symm, h⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := cross D.coe (fun w => S.testBit w.val = true)
    (hD.1.preconnected ⟨a, haD⟩ ⟨b, hbD⟩) haS (by simp [hbS])
  have hpq' : D.Adj p.val q.val := hpq
  obtain ⟨k, hk, hx, he⟩ := (sub_adj_iff D _ _).1 hpq'
  refine ⟨k, hk, hx, ?_⟩
  simp only [Bool.not_eq_true] at hq
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hp, hq]; decide
  · rw [h1, h2, hp, hq]; decide

end OMA.Cex
namespace OMA.Cex
open OMA.S_mo_332183

def cb (k : ℕ) : Bool := cL.getD k false
def inC (v : Fin 30) : Prop := v.val ≠ 1 ∧ v.val ≠ 19
instance : DecidablePred inC := fun v => by unfold inC; infer_instance

def vm (v : Fin 30) : ℕ := 2 ^ ii v ||| 2 ^ jj v ||| 2 ^ ll v
def vCons (v : Fin 30) : Cons := ⟨[], vm v, 0⟩
def footCons (u v : Fin 30) : Cons := ⟨[], vm u ||| vm v, 0⟩
def degCons (v : Fin 30) : List Cons :=
  [⟨[], 0, 2 ^ ii v ||| 2 ^ jj v ||| 2 ^ ll v⟩, ⟨[], 2 ^ ii v ||| 2 ^ jj v, 2 ^ ll v⟩,
   ⟨[], 2 ^ jj v ||| 2 ^ ll v, 2 ^ ii v⟩, ⟨[], 2 ^ ll v ||| 2 ^ ii v, 2 ^ jj v⟩]

def cutWF (S p1 p2 X : ℕ) : Bool :=
  decide (p1 < 2 ^ 45) && decide (p2 < 2 ^ 45) && (List.range 45).all (fun k =>
    p1.testBit k == (S.testBit (ea k).val || S.testBit (eb k).val) &&
    p2.testBit k == (!S.testBit (ea k).val || !S.testBit (eb k).val) &&
    X.testBit k == (S.testBit (ea k).val != S.testBit (eb k).val))

def okCut (L : List ℕ) (c : Cons) : Bool :=
  c == ⟨[c.prem.getD 0 0, c.prem.getD 1 0], c.pos, 0⟩ &&
    L.any (fun S => cutWF S (c.prem.getD 0 0) (c.prem.getD 1 0) c.pos)

def okDeg (c : Cons) : Bool := (List.finRange 30).any fun v => (degCons v).contains c

def ok1 (c : Cons) : Bool :=
  okDeg c || (List.finRange 30).any (fun v => decide (inC v) && c == vCons v) || c == hC ||
    okCut cutS1 c

instance (k : ℕ) (v : Fin 30) : Decidable (Inc k v) := by unfold Inc; infer_instance

def chordEnd (v : Fin 30) : Bool :=
  (List.range 45).any fun k => decide (Inc k v) && decide (inC (ea k)) && decide (inC (eb k)) && !cb k

def nb3 (v : Fin 30) : List (Fin 30) := [oo (ii v) v, oo (jj v) v, oo (ll v) v]

def ok2 (c : Cons) : Bool :=
  okDeg c || c == hC || (List.finRange 30).any (fun v => chordEnd v && c == vCons v) ||
    (List.finRange 30).any (fun v => !decide (inC v) &&
      (nb3 v).any fun u => decide (inC u) && c == footCons u v) || okCut cutS2 c

theorem all1 : cs1.all ok1 = true := by decide +kernel
theorem all2 : cs2.all ok2 = true := by decide +kernel

theorem ex_vm (x : ℕ → Bool) (v : Fin 30) :
    (∃ t, (vm v).testBit t = true ∧ x t = true) ↔ inD x v := by
  simp [vm, inD, Nat.testBit_or, Nat.testBit_two_pow, or_and_right, exists_or, or_assoc]

theorem sat_v (x : ℕ → Bool) (v : Fin 30) (h : inD x v) : (vCons v).Sat x :=
  fun _ => Or.inl ((ex_vm x v).2 h)

theorem sat_foot (x : ℕ → Bool) (u v : Fin 30) (h : inD x u ∨ inD x v) : (footCons u v).Sat x := by
  intro _; left
  rcases h with h | h
  · obtain ⟨t, ht, hx⟩ := (ex_vm x u).2 h
    exact ⟨t, by simp [footCons, Nat.testBit_or, ht], hx⟩
  · obtain ⟨t, ht, hx⟩ := (ex_vm x v).2 h
    exact ⟨t, by simp [footCons, Nat.testBit_or, ht], hx⟩

theorem sat_deg (x : ℕ → Bool) (h : ∀ v, cnt x v = 0 ∨ cnt x v = 2) (v : Fin 30) (c : Cons)
    (hc : c ∈ degCons v) : c.Sat x := by
  have hv := h v
  simp only [degCons, List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold cnt at hv
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [Cons.Sat, Nat.testBit_or, Nat.testBit_two_pow, or_and_right, exists_or] <;>
    revert hv <;> cases x (ii v) <;> cases x (jj v) <;> cases x (ll v) <;> simp

theorem hC_wf : ∀ k < 45, hC.pos.testBit k = !cb k ∧ hC.neg.testBit k = cb k := by decide

theorem sat_h (x : ℕ → Bool) (h : ∃ k < 45, x k ≠ cb k) : hC.Sat x := by
  intro _
  obtain ⟨k, hk, hne⟩ := h
  obtain ⟨h1, h2⟩ := hC_wf k hk
  cases hc : cb k
  · left; refine ⟨k, by rw [h1, hc]; rfl, ?_⟩
    rw [hc] at hne; simpa using hne
  · right; refine ⟨k, by rw [h2, hc], ?_⟩
    rw [hc] at hne; simpa using hne

theorem bit_lt {p i : ℕ} (hp : p < 2 ^ 45) (h : p.testBit i = true) : i < 45 := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact absurd h (by decide)

theorem sat_cut (x : ℕ → Bool) (hF : CutF x) (S p1 p2 X : ℕ) (h : cutWF S p1 p2 X = true) :
    (⟨[p1, p2], X, 0⟩ : Cons).Sat x := by
  intro hp
  obtain ⟨i, hi1, hxi⟩ := hp p1 (by simp)
  obtain ⟨j, hj1, hxj⟩ := hp p2 (by simp)
  simp only [cutWF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hp1, hp2⟩, hall⟩ := h
  have hi := bit_lt hp1 hi1
  have hj := bit_lt hp2 hj1
  rw [(hall i hi).1.1, Bool.or_eq_true] at hi1
  rw [(hall j hj).1.2] at hj1
  have hj1' : S.testBit (ea j) = false ∨ S.testBit (eb j) = false := by
    revert hj1; cases S.testBit (ea j) <;> cases S.testBit (eb j) <;> simp
  obtain ⟨k, hk, hxk, hne⟩ := hF S i j hi hj hxi hxj hi1 hj1'
  left
  refine ⟨k, ?_, hxk⟩
  rw [(hall k hk).2]
  simpa using hne

theorem sat_okCut (x : ℕ → Bool) (hF : CutF x) (L : List ℕ) (c : Cons) (h : okCut L c = true) :
    c.Sat x := by
  simp only [okCut, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨hc, S, -, hS⟩ := h
  rw [hc]
  exact sat_cut x hF S _ _ _ hS

theorem sat_okDeg (x : ℕ → Bool) (h : ∀ v, cnt x v = 0 ∨ cnt x v = 2) (c : Cons)
    (hc : okDeg c = true) : c.Sat x := by
  simp only [okDeg, List.any_eq_true, List.contains_iff_mem] at hc
  obtain ⟨v, -, hv⟩ := hc
  exact sat_deg x h v c hv

end OMA.Cex
namespace OMA.Cex
theorem chk1 : check cs1 tr1 0 0 = true := by decide +kernel
theorem chk2 : check cs2 tr2 0 0 = true := by decide +kernel
end OMA.Cex
namespace OMA.Cex
open OMA.S_mo_332183
open scoped symmDiff

theorem cEdgeVert : ∀ a b : Fin 30, EAb cb a b → inC a := by decide +kernel

def Csub : G.Subgraph where
  verts := {v | inC v}
  Adj := EAb cb
  adj_sub := fun h => by
    obtain ⟨k, hk, -, he⟩ := h
    exact ⟨k, hk, rfl, he⟩
  edge_vert := fun h => cEdgeVert _ _ h
  symm := ⟨fun _ _ h => EAb_symm h⟩

theorem edge_uniq : ∀ k < 45, ∀ k' < 45,
    ((ea k' = ea k ∧ eb k' = eb k) ∨ (ea k' = eb k ∧ eb k' = ea k)) → k' = k := by decide

theorem EAb_edge (f : ℕ → Bool) {k : ℕ} (hk : k < 45) {v w : Fin 30}
    (he : (ea k = v ∧ eb k = w) ∨ (ea k = w ∧ eb k = v)) : EAb f v w ↔ f k = true := by
  constructor
  · rintro ⟨k', hk', hf, he'⟩
    have : k' = k := by
      apply edge_uniq k hk k' hk'
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
      · left; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
    rw [← this]; exact hf
  · intro hf; exact ⟨k, hk, hf, he⟩

theorem EAb_congr {f g : ℕ → Bool} (h : ∀ k < 45, f k = g k) (a b : Fin 30) :
    EAb f a b ↔ EAb g a b := by
  constructor
  · rintro ⟨k, hk, hf, he⟩; exact ⟨k, hk, (h k hk) ▸ hf, he⟩
  · rintro ⟨k, hk, hf, he⟩; exact ⟨k, hk, (h k hk).symm ▸ hf, he⟩

theorem inD_cb : ∀ v : Fin 30, inD cb v ↔ inC v := by unfold inD; decide

theorem iilt (v : Fin 30) : ii v < 45 ∧ jj v < 45 ∧ ll v < 45 :=
  ⟨(incData v).1, (incData v).2.1, (incData v).2.2.1⟩

theorem diff_of_ne (D : G.Subgraph) (hD : IsCircuit D) (hne : D ≠ Csub) :
    ∃ k < 45, xD D k ≠ cb k := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply hne
  have hadj : ∀ v w, D.Adj v w ↔ Csub.Adj v w := fun v w => by
    rw [sub_adj_iff]; exact EAb_congr hc v w
  apply SimpleGraph.Subgraph.ext
  · ext v
    rw [circ_inD D hD]
    show inD (xD D) v ↔ inC v
    rw [← inD_cb]
    obtain ⟨a, b, c⟩ := iilt v
    unfold inD; rw [hc _ a, hc _ b, hc _ c]
  · funext v w; exact propext (hadj v w)

def Fdeg (x : ℕ → Bool) : Prop := ∀ v, cnt x v = 0 ∨ cnt x v = 2

theorem sat1 (x : ℕ → Bool) (hd : Fdeg x) (hF : CutF x) (hv : ∀ v, inC v → inD x v)
    (hh : ∃ k < 45, x k ≠ cb k) (c : Cons) (hc : ok1 c = true) : c.Sat x := by
  simp only [ok1, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  rcases hc with ((h | ⟨v, -, hv', rfl⟩) | rfl) | h
  · exact sat_okDeg x hd c (by simpa [okDeg] using h)
  · exact sat_v x v (hv v hv')
  · exact sat_h x hh
  · exact sat_okCut x hF _ c h

theorem stableC : Stable Csub := by
  intro D hD hsub
  by_contra hne
  have hall := List.all_eq_true.1 all1
  refine unsat_of_check cs1 tr1 chk1 (xD D) (fun c hc => sat1 (xD D) (circ_cnt D hD) (circ_cut D hD)
    (fun v hv => (circ_inD D hD v).1 (hsub hv)) (diff_of_ne D hD hne) c (hall c hc))

theorem sat2 (x : ℕ → Bool) (hd : Fdeg x) (hF : CutF x)
    (hh : ∃ k < 45, x k ≠ cb k) (hch : ∀ v, chordEnd v = true → inD x v)
    (hft : ∀ v u, ¬ inC v → inC u → u ∈ nb3 v → inD x u ∨ inD x v)
    (c : Cons) (hc : ok2 c = true) : c.Sat x := by
  simp only [ok2, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  rcases hc with (((h | rfl) | ⟨v, -, hv', rfl⟩) | ⟨v, -, hv', u, hu, hu', rfl⟩) | h
  · exact sat_okDeg x hd c (by simpa [okDeg] using h)
  · exact sat_h x hh
  · exact sat_v x v (hch v hv')
  · exact sat_foot x u v (hft v u hv' hu' hu)
  · exact sat_okCut x hF _ c h

theorem noVerto (D : G.Subgraph) (hV : IsVertocycle Csub D) : False := by
  obtain ⟨hD, hH, hch, hft⟩ := hV
  have hall := List.all_eq_true.1 all2
  refine unsat_of_check cs2 tr2 chk2 (xD D) (fun c hc => sat2 (xD D) (circ_cnt D hD) (circ_cut D hD)
    ?_ ?_ ?_ c (hall c hc))
  · obtain ⟨⟨v, hv⟩⟩ := hH.nonempty
    obtain ⟨w, hvw⟩ := (SimpleGraph.mem_support _).1 hv
    have hx : ¬ (Csub.Adj v w ↔ D.Adj v w) := by
      intro hiff
      simp [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, hiff] at hvw
    have hG : G.Adj v w := by
      by_cases h : Csub.Adj v w
      · exact Csub.adj_sub h
      · exact D.adj_sub ((not_iff.1 hx).1 h)
    obtain ⟨k, hk, -, he⟩ := (hG : EAb _ v w)
    refine ⟨k, hk, fun heq => hx ?_⟩
    rw [sub_adj_iff D]
    show EAb cb v w ↔ EAb (xD D) v w
    rw [EAb_edge cb hk he, EAb_edge _ hk he, heq]
  · intro v hv
    simp only [chordEnd, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hv
    obtain ⟨k, hk, ⟨⟨hinc, ha⟩, hb⟩, hc⟩ := hv
    have hchord : IsChord Csub (ea k) (eb k) := by
      refine ⟨⟨k, hk, rfl, Or.inl ⟨rfl, rfl⟩⟩, ha, hb, fun h => ?_⟩
      have := (EAb_edge cb hk (Or.inl ⟨rfl, rfl⟩)).1 h
      rw [hc] at this; exact absurd this (by decide)
    obtain ⟨h1, h2⟩ := hch _ _ hchord
    rcases hinc with rfl | rfl
    · exact (circ_inD D hD _).1 h1
    · exact (circ_inD D hD _).1 h2
  · intro v u hv hu hmem
    have hG : G.Adj v u := by
      show EAb (fun _ => true) v u
      rw [EAb_iff]
      simp only [nb3, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    have := hft v u ⟨hv, hu, hG⟩
    by_cases huD : u ∈ D.verts
    · exact Or.inl ((circ_inD D hD u).1 huD)
    · exact Or.inr ((circ_inD D hD v).1 (this huD))

end OMA.Cex
namespace OMA.Cex
open OMA.S_mo_332183

def chainB (sb : Fin 30 → Bool) (R : Fin 30 → Fin 30 → Bool) (p : Fin 30 → Fin 30) (r : Fin 30) :
    ℕ → Fin 30 → Bool
  | 0, v => v == r
  | n + 1, v => v == r || (sb (p v) && R v (p v) && chainB sb R p r n (p v))

theorem chain_reach {s : Set (Fin 30)} (K : SimpleGraph s) (sb : Fin 30 → Bool)
    (hs : ∀ v, v ∈ s ↔ sb v = true) (R : Fin 30 → Fin 30 → Bool)
    (hR : ∀ u v (hu : u ∈ s) (hv : v ∈ s), R u v = true → K.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (p : Fin 30 → Fin 30) (r : Fin 30) (hr : r ∈ s) :
    ∀ n v (hv : v ∈ s), chainB sb R p r n v = true → K.Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
  intro n
  induction n with
  | zero =>
    intro v hv h
    simp only [chainB, beq_iff_eq] at h
    subst h; rfl
  | succ n ih =>
    intro v hv h
    simp only [chainB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · subst h; rfl
    · have hp : p v ∈ s := (hs _).2 h1
      exact (SimpleGraph.Adj.reachable (hR v (p v) hv hp h2)).trans (ih (p v) hp h3)

theorem chain_conn {s : Set (Fin 30)} (K : SimpleGraph s) (sb : Fin 30 → Bool)
    (hs : ∀ v, v ∈ s ↔ sb v = true) (R : Fin 30 → Fin 30 → Bool)
    (hR : ∀ u v (hu : u ∈ s) (hv : v ∈ s), R u v = true → K.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (p : Fin 30 → Fin 30) (r : Fin 30) (hr : sb r = true) (N : ℕ)
    (h : ∀ v, sb v = true → chainB sb R p r N v = true) : K.Connected := by
  have hr' : r ∈ s := (hs r).2 hr
  have key : ∀ a : s, K.Reachable a ⟨r, hr'⟩ := fun ⟨a, ha⟩ =>
    chain_reach K sb hs R hR p r hr' N a ha (h a ((hs a).1 ha))
  rw [SimpleGraph.connected_iff]
  exact ⟨fun a b => (key a).trans (key b).symm, ⟨⟨r, hr'⟩⟩⟩

def toF (n : ℕ) : Fin 30 := ⟨n % 30, Nat.mod_lt _ (by decide)⟩

def nbR (u v : Fin 30) : Bool := (nb3 u).contains v

theorem nbR_adj (u v : Fin 30) (h : nbR u v = true) : G.Adj u v := by
  show EAb (fun _ => true) u v
  rw [EAb_iff]
  simp only [nbR, nb3, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr ⟨rfl, h⟩)

-- C is a circuit
def cR (u v : Fin 30) : Bool := decide (EAb cb u v)

theorem cChain : ∀ v : Fin 30, decide (inC v) = true →
    chainB (fun v => decide (inC v)) cR (fun v => toF (cPar.getD v.val 0)) (toF 2) 30 v = true := by
  decide +kernel

theorem cDeg : ∀ v : Fin 30, inC v → cnt cb v = 2 := by unfold cnt; decide

theorem circC : IsCircuit Csub := by
  refine ⟨?_, ?_⟩
  · refine chain_conn Csub.coe (fun v => decide (inC v)) (fun v => by simp; rfl) cR ?_
      (fun v => toF (cPar.getD v.val 0)) (toF 2) (by decide) 30 cChain
    intro u v hu hv h
    exact (of_decide_eq_true h : EAb cb u v)
  · rintro ⟨v, hv⟩
    rw [coe_nbr_ncard]
    show {w | EAb cb v w}.ncard = 2
    rw [ncard_EAb]
    exact cDeg v hv

theorem domC : Dominates Csub := by
  have : ∀ u v : Fin 30, EAb (fun _ => true) u v → inC u ∨ inC v := by decide +kernel
  intro u v h
  exact this u v h

theorem degG (v : Fin 30) : (G.neighborSet v).ncard = 3 := by
  show {w | EAb (fun _ => true) v w}.ncard = 3
  rw [ncard_EAb]; rfl

def AdjN : ℕ := 145108301246887664778339577558046277512458248512479969747386932655046217741401722107749031715501369874385196869468546020217640405625191198694795410504619231664712590894395558211789984289657680847659251650312807429762766460230769706188823395232642471541818024878147586
def tblL : List (List (ℕ × ℕ)) := [
  [(2, 494269183784743732092567347454835455346936064), (2, 494269183784743732092567347454835455346935808), (10, 514081954472060802753279905268587966210703648), (2, 494269183784743732092567347460462725793057056), (7, 494568802423346518645913033627755364929965312), (16, 647581533104876600325702447464873683069268224), (2, 494269183784743732092567347460464917300185344), (2, 494269183784743732092567347460464748722718976), (2, 494269183784743732092567347454832156812052768), (2, 494269183784743732092567347454378058509781248), (2, 494269184241665855643632178757637832970406144), (16, 647581533104876600325702446420038569653530880), (2, 494269183784743732092567332466855895457925376), (2, 494269183784743732092567195268774634778069248), (2, 494269183784743732092533110297834650419136768), (2, 494269183800320622667529588498756672585533696), (5, 494568382373021945122427314642681072442216736), (5, 494568382373021944575992844176868685475025184), (7, 494568802423346483983591933637107667759730944), (5, 494568382373021232102814609212852347438436640), (5, 494568382372990253891271531856853271753855264), (2, 494269182454826134381127317756614188522866944), (2, 494269183765272618873061743847846094112360704), (2, 494269183369359983409781137172395749009328384), (2, 494269155870955820609334016474887189459699968), (2, 494268333078826429746408689018316875926407424), (2, 494232433289116270738513302997232824380098816), (5, 493435922655909061949871126898357764726264096), (10, 491781209273530179611744186995939604704727328), (2, 3652789417070022978765017173881458457118976)],
  [(0, 0), (2, 494269183784743732092567347454835455346935819), (10, 514081954472060802753279905268587966210703371), (2, 494269183784743732092567347460468223351195659), (7, 494568802423346518645913033627755364929965067), (16, 647581533104876600325702447464873683069267997), (2, 494269183784743732092567347460464917300185099), (2, 494269183784743732092567347460464748722718731), (2, 494269183784743732092567347454832156812052491), (2, 494269183784743732092567347454378058509781003), (2, 494269184241665855643632178757637832970405899), (16, 647581533104876600325702446420038569653530653), (2, 494269183784743732092567332466855895457925131), (5, 494568382373021945156277086559138401464946699), (2, 494269183784743732092533110297834650419136523), (2, 494269183800320622667529588498756672585533451), (5, 494568382373021945122427314642681072442216459), (5, 494568382373021944575992844176868685475024907), (0, 3776402304057641167094867714824828861091840), (5, 494568382373021232102814609212852347438436363), (5, 494568382372990253891271531856853271753854987), (2, 494269182454826134381127317756614188522866699), (2, 494269183765272618873061743847846094112360459), (2, 494269183369359983409781137172395749009328139), (2, 494269155870955820609334016474887189459699723), (2, 494268333078826429746408689018316875926407179), (2, 494232433289116270738513302997232824380098571), (5, 493435922655909061949871126898357764726263819), (10, 491781209273530179611744186995939604704727051), (2, 3652789417070022978765017173881458457118731)],
  [(0, 0), (0, 0), (10, 514081954472060802753279905268587966210703649), (10, 514081954472060802753279905268587966210507041), (10, 514081954472060802753279905268587966197072161), (10, 23465560104387093639494103090180027749433633), (10, 514081954472060802753279905268582461136437537), (10, 23465560104387093639494103090174187801936161), (10, 514081954472060802753279905268581369140936993), (10, 514081954472060802753279905268165753745637643), (14, 647710420368551531450846782588425230152368157), (10, 23465560104387093639494103090180027984314657), (10, 514081954472060802753279598591502925153108235), (10, 514081954472060802753279462546730197173076257), (10, 514081954472060802753262196394277205041152289), (10, 514081954472060802752460574683810082766127393), (14, 650498013518367859322987008464953277227991069), (14, 650498013518367858764463279802994598513737757), (10, 514081954472060779232419158846362743127343393), (10, 514081954472059729459265844843889628670001441), (10, 514081954472030379138874427762952045333774625), (14, 647710420575269850131264607557176914607341597), (10, 514081954438310873172626436940032128375259425), (14, 647710419496245659216995741003183146191290397), (14, 647710387137567683093498836615194760973647901), (10, 514080933624960039937889515144765670906069281), (14, 647680475520262488866062005648866932407140381), (10, 512949494754947638534484876793732639501779233), (10, 491781209273530179611744186995939604704723233), (10, 23465560104387093639494103270324013079134497)],
  [(0, 0), (0, 0), (0, 0), (2, 494269183784743732092567347460462725793057067), (14, 647710420368551531450846782614320928004272157), (10, 3952408055672798390650349601612711431508257), (2, 494269183784743732092567347460462718276864299), (10, 3952408055672798390650349601606871483945249), (2, 494269183784743732092567347460461626281429291), (2, 494269183784743732092567347460010826514040843), (2, 494269184241665855643632178757635603882314027), (10, 3952408055672798390650349601612711666389281), (2, 494269183784743732092567332466853666369833259), (5, 494568382373021945156277086558751373371904011), (2, 494269183784743732092533110303461920865257771), (2, 494269183800320622667529588504383943031654699), (5, 494568382373021945122427314642681072442150923), (5, 494568382373021944575992844176868685474959371), (0, 3776402304057641167095047575781338113904640), (5, 494568382373021232102814609212852347438370827), (5, 494568382372990253891271531856853271753789451), (2, 494269182454826134381127317762241458968987947), (2, 494269183765272618873061743853473364558481707), (2, 494269183369359983409781137178023019455449387), (2, 494269155870955820609334016480514459905820971), (2, 494268333078826429746408689023944146372528427), (2, 494232433289116270738513303002860094826219819), (5, 493435922655909061949871126898357764726198283), (10, 491781209273530179611744186995939604704530721), (2, 3652789417070022978765017179508728903239979)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (2, 3652789417070022978765196849069979663927553), (2, 3652789417070022978765196849069979429046529), (14, 647710420368551531450846782614320919414599709), (14, 647710420368551531450846782614320756205842461), (7, 494568802423346518645913033627748767860198699), (7, 494568802423346518645913033627333152464899339), (2, 3652789873992146529830028151872357287397633), (2, 3652789417070022978765196849069979663927553), (2, 3652789417070022978765186472776438202304769), (2, 3652789417070022978764864807676652891998465), (2, 3652789417070022978747487974759218494376193), (7, 494568802423346518645081897126770307372354827), (7, 494568802423346518625361294694306668959960331), (7, 494568802423346517846813066862485480449182987), (0, 3776402304057641167095047575781338108922880), (7, 494568802423345449065719091059197852086635787), (7, 494568802423316095031507556122119444053036299), (2, 3652788087152425267325167150848712839858433), (2, 3652789397598909759259593242080618429352193), (2, 3652789001686274295978986566630273326319873), (2, 3652761503282111495531865869121713776691457), (2, 3651938711152720632606538412551400243398913), (2, 3616038921442561624711152391467348697090305), (10, 512949494754947638534484876793732639488150817), (10, 491781209273530179611744186995939604691094817), (2, 3652789417070022978765196849069979663927553)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 3652789417070022978765016993737473228081409), (2, 3652789417070022978765016999367106980022529), (2, 3652789417070022978765016999366766603864321), (10, 3952408055672798390650349601606114361938209), (2, 3652789417070022978765016993280076390926593), (2, 3652789873992146529829848296539850851551489), (2, 3652789417070022978765016993737473228081409), (2, 3652789417070022978765002005757913339070721), (2, 3652789417070022978764864807676652659214593), (2, 3652789417070022978747308119426712058530049), (10, 3952408055672798389831019016834827987128609), (10, 3952408055672798370098610668164015461699873), (12, 3952408055672808733027266995544656270594337), (0, 3776402304057641167095047575781372113193984), (10, 3952408055671725096636289176914373891002657), (10, 3952408055642374776244872095976790554775841), (2, 3652788087152425267324987295516206404012289), (2, 3652789397598909759259413386748111993506049), (2, 3652789001686274295978806711297766890473729), (2, 3652761503282111495531686013789207340845313), (2, 3651938711152720632606358557218893807552769), (2, 3616038921442561624710972536134842261244161), (10, 2819948338559634171855321126757384722780449), (10, 1164814905856470497958384817531666243457313), (2, 3652789417070022978765016993737473228081409)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567347460464917300185345), (2, 494269183784743732092567347460464745501493505), (2, 494269183784743732092567347460461618765302059), (2, 494269183784743732092567347460007520463030529), (2, 494269184241665855643632178757637795389442305), (2, 3652789417070022978765016999366935315548417), (2, 494269183784743732092567332466855857876961537), (2, 494269183784743732092567195268774597197105409), (2, 494269183784743732092533110303464112372386049), (2, 494269183800320622667529588504386134538782977), (5, 494568382373021945122427314642675567367884811), (5, 494568382373021944575992844176863180400693259), (0, 3776402304057641167095047575781329524231168), (5, 494568382373021232102814609212846842364104715), (5, 494568382372990253891271531856847766679523339), (2, 494269182454826134381127317762243650476116225), (2, 494269183765272618873061743853475556065609985), (2, 494269183369359983409781137178025210962577665), (2, 494269155870955820609334016480516651412949249), (2, 494268333078826429746408689023946337879656705), (2, 494232433289116270738513303002862286333348097), (5, 493435922655909061949871126898352259651932171), (10, 491781209273530179611744186995934099630461217), (2, 3652789417070022978765017179510920410368257)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567347460464748722718977), (2, 494269183784743732092567347460461450187835691), (2, 494269183784743732092567347460007351885564161), (2, 494269184241665855643632178757637626811975937), (2, 3652789417070022978765016999366766738082049), (14, 647710420368551531450846772238027214749437981), (14, 647710420368551531450846450572927429439131677), (2, 494269183784743732092533110303463943794919681), (2, 494269183800320622667529588504385965961316609), (10, 3952408055672798370098610668158175514202401), (12, 3952408055672808733027266995544313881170209), (0, 3776402304057641167095047575781166315473920), (10, 3952408055671725096636289176908533943505185), (10, 3952408055642374776244872095970950607278369), (2, 494269182454826134381127317762243481898649857), (2, 494269183765272618873061743853475387488143617), (2, 494269183369359983409781137178025042385111297), (2, 494269155870955820609334016480516482835482881), (2, 494268333078826429746408689023946169302190337), (2, 494232433289116270738513303002862117755881729), (10, 2819948338559634171855321126751544775282977), (10, 1164814905856470497958384817525826295959841), (2, 3652789417070022978765017179510751832901889)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567347454832156812052779), (2, 494269183784743732092567347454374759974897675), (2, 494269184241665855643632178757634534435522859), (10, 3952408055672798390650349601606114596819233), (2, 494269183784743732092567332466852596923042091), (5, 494568382373021945156277086558744776302202891), (2, 494269183784743732092533110297831351884253483), (2, 494269183800320622667529588498753374050650411), (5, 494568382373021945122427314642674475372449803), (5, 494568382373021944575992844176862088405258251), (0, 3776402304057641167095047575780237528600576), (5, 494568382373021232102814609212845750368669707), (5, 494568382372990253891271531856846674684088331), (2, 494269182454826134381127317756610889987983659), (2, 494269183765272618873061743847842795577477419), (2, 494269183369359983409781137172392450474445099), (2, 494269155870955820609334016474883890924816683), (2, 494268333078826429746408689018313577391524139), (2, 494232433289116270738513302997229525845215531), (5, 493435922655909061949871126898351167656497163), (10, 491781209273530179611744186995933007634960673), (2, 3652789417070022978765017173878159922235691)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567347454378058509781249), (2, 494269184241665855643632178757180436133251329), (2, 3652789417070022978765016993280076525144321), (2, 494269183784743732092567332466398498620770561), (2, 494269183784743732092567196421660955012827393), (2, 494269183784743732092533110297377253581981953), (2, 494269183800320622667529588498299275748378881), (5, 494568382373021945122427314642223675605061643), (5, 494568382373021944575992844176411288637870091), (0, 3776402304057641167094867714361935539735552), (5, 494568382373021232102814609212394950601281547), (5, 494568382372990253891271531856395874916700171), (2, 494269182454826134381127317756156791685712129), (2, 494269183765272618873061743847388697275205889), (2, 494269183369359983409781137171938352172173569), (2, 494269155870955820609334016474429792622545153), (2, 494268333078826429746408689017859479089252609), (2, 494232433289116270738513302996775427542944001), (5, 493435922655909061949871126897900367889109003), (10, 491781209273530179611744186995517392239661323), (2, 3652789417070022978765017173424061619964161)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269184241665855643632178757637832970406145), (2, 3652789873992146529829848296539850985769217), (2, 494269184241665855643632163769658273081395457), (2, 494269184241665855643632026571577012401539329), (2, 494269184241665855643597941600637028042606849), (2, 494269184257242746218594419801559050209003777), (14, 650498013518367859322987008439057579370614813), (14, 650498013518367858764463279777098900656361501), (14, 647710420368551507929986036166200007069011997), (14, 647710420368550735455401522088908470015496221), (14, 647710420368520113770589758922428565278691357), (14, 647710420575269850131264607549295615259447325), (2, 494269184222194742424126575150648471735830785), (2, 494269183369359983409781137164514449661430017), (2, 494269156327877944160398847777689567083170049), (2, 494268333535748553297473520321119253549877505), (2, 494232433746038394289578134300035202003568897), (14, 646752185223302168737733919693897370868912157), (14, 625409675170020908309311064315776868646391837), (2, 3652789873992146529829848476683836080589057)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 3652789417070022978765016993737473362299137), (2, 3652789417070022978765002005757913473288449), (2, 3652789417070022978764864807676652793432321), (2, 3652789417070022978747308119426712192747777), (10, 3952408055672798389831019016834828222009633), (10, 3952408055672798370098610668164015696580897), (12, 3952408055672808733027266995544656505475361), (0, 3776402304057641167095047575781372348075008), (10, 3952408055671725096636289176914374125883681), (10, 3952408055642374776244872095976790789656865), (2, 3652788087152425267324987295516206538230017), (2, 3652789397598909759259413386748112127723777), (2, 3652789001686274295978806711297767024691457), (2, 3652761503282111495531686013789207475063041), (2, 3651938711152720632606358557218893941770497), (2, 3616038921442561624710972536134842395461889), (10, 2819948338559634171855321126757384957661473), (10, 1164814905856470497958384817531666478338337), (2, 3652789417070022978765016993737473362299137)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567332466855895457925377), (2, 494269183784743732092567184892481093316446465), (2, 494269183784743732092533095309855090530126081), (2, 494269183800320622667529573510777112696523009), (5, 494568382373021945122427299654701512553205771), (5, 494568382373021944575992829188889125586014219), (0, 3776402304057641167095037193858297118329856), (5, 494568382373021232102814594224872787549425675), (5, 494568382372990253891271516868873711864844299), (2, 494269182454826134381127302768634628633856257), (2, 494269183765272618873061728859866534223350017), (2, 494269183369359983409781122184416189120317697), (2, 494269155870955820609334001486907629570689281), (2, 494268333078826429746408674030337316037396737), (2, 494232433289116270738513288009253264491088129), (5, 493435922655909061949871111910378204837253131), (10, 491781209273530179611743880318854563647131915), (2, 3652789417070022978765002185901898568108289)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092567195268774634778069249), (2, 494269183784743732092532958111773829850269953), (2, 494269183800320622667529436312695852016666881), (5, 494568382373021945122427163609541756480196619), (5, 494568382373021944575992693143729369513005067), (0, 3776402304057641167094715534388011342236672), (5, 494568382373021232102814458179713031476416523), (5, 494568382372990253891271380823713955791835147), (2, 494269182454826134381127165570553367954000129), (2, 494269183765272618873061591661785273543493889), (2, 494269183369359983409780984986334928440461569), (2, 494269155870955820609333864288826368890833153), (2, 494268333078826429746408536832256055357540609), (2, 494232433289116270738513150811172003811232001), (5, 493435922655909061949870975865218448764243979), (10, 491781209273530179611743744274081835667099937), (2, 3652789417070022978764864987820637888252161)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183784743732092533110297834650419136769), (2, 494269183800320622667495351341755867657734401), (7, 494568802423346518625327057537305864037404939), (7, 494568802423346517846778829705484675526627595), (7, 494568802423346483983557696480106862831931659), (7, 494568802423345449065684853902197047164080395), (7, 494568802423316095031473318965118639130480907), (2, 494269182454826134381093080599613383595067649), (2, 494269183765272618873027506690845289184561409), (2, 494269183369359983409746900015394944081529089), (2, 494269155870955820609299779317886384531900673), (2, 494268333078826429746374451861316070998608129), (2, 494232433289116270738479065840232019452299521), (10, 493436342706233343285623414430854562014499105), (10, 491781209273530179611726478121628843535175969), (2, 3652789417070022978747308299570697287567617)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183800320622667529588498756672585533697), (5, 494568382387300761714982942941067338627223563), (5, 494568382387300760936434715109246150116446219), (7, 494568802423346483982760797136122610202120459), (5, 494568382387300048501942106372897945670455307), (5, 494568382387269070290399029016898869985873931), (2, 494269182470403024956089558800535405761464577), (2, 494269183765272618872419502006175822363298049), (2, 494269183384936873984743378216316966247926017), (2, 494269155886532711184296257518808406698297601), (2, 494268333094403320321370930062238093165005057), (2, 494232433304693161313475544041154041618696449), (5, 493435922670187878348998624058403362958282763), (10, 491781209273530179610924856411161721260151073), (10, 3952408055672798389831019196978813316829473)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 494568382373021945122427314642681072442216459), (5, 494568382373021944542142921227659068583251979), (0, 3776402304057641146543308642332642144160768), (5, 494568382373021232068964686263642730546663435), (5, 494568382372990253857421608907643654862082059), (5, 494568382372088954280659337803179498883059723), (5, 494568382353550831902921711035691711207641099), (11, 494392796256347636239863816272051115618734091), (5, 494568349142322050499530492047504565433602059), (7, 494567781576245755809970904570484373660569867), (11, 494362851823442342337865249589036826353733643), (5, 493435922655909061916021203949148147834490891), (10, 491781209273530179591192448062490908734722337), (10, 3952408055672798370098610848308000791400737)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 494568382373021944575992844176868685475024907), (7, 494568802423346483184491966871837783278948619), (5, 494568382373021231522530215797830343579471883), (5, 494568382372990253310987138441831267894890507), (5, 494568382372088953734224867337367111915868171), (5, 494568382353550831356487240569879324240449547), (11, 494392796256347635693429345806238728651542539), (5, 494568349142322049953096021581692178466410507), (7, 494567781576245755031422676738663185149792523), (11, 494362851823442341791430779123224439386542091), (5, 493435922655909061369586733483335760867299339), (14, 625409675170020907730235596746265191819513885), (23, 26253153794202294008618916474797199067386145)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3776402304057641167095047575781338114165760), (0, 3776402304056848885469904932405402674662400), (7, 494568802423316060369186456131471746882801931), (0, 3776402303084085506119767395431870052436992), (7, 494568802389596554402926659392344655811252491), (0, 3776401888673892484308837293341631776558080), (0, 3776369073073792809747101594669569587547136), (7, 494567781576245721168201543513285372455096587), (0, 3746457455768598582310270610327342511557632), (0, 2818167158808278453982184681253478830705664), (0, 988809154241313274403082791700292925918208), (10, 3952408055672774869789603359531473678045473)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 494568382373021232102814609212852347438436363), (5, 494568382372989540837808903477814929858301963), (5, 494568382372088241261046632373350773879279627), (5, 494568382353550118883309005605862986203861003), (11, 494392796256346843978790412562123876149235723), (5, 494568349142321337479917786617675840429821963), (7, 494567781576244686250328700935375556787245323), (11, 494362851823441550076791845879109586884235275), (1, 2819528288234639782622876201868028426849313), (10, 491781209273529106317730126571241267164025121), (10, 3952408055671725096636289357058359220703521)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 494568382372990253891271531856853271753854987), (5, 494568382372057263049503555017351698194698251), (5, 494568382353519140671765928249863910519279627), (14, 647710419496214241536738717337186481317613597), (5, 494568349142290359268374709261676764745240587), (2, 494268333078802344385004352659688438565505281), (14, 647680475520231071185804981982870267533463581), (5, 493435922655877370684865421163320347146129419), (10, 491781209273499755997338709490303683827798305), (10, 3952408055642374776244872276120775884476705)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269182454826134381127317756614188522866945), (2, 494269182435355021161621714149624827288291585), (2, 494269182039442385698341107474174482185259265), (2, 494269155870266218682809859680472982915975425), (2, 494268331748908832034968659320095609102338305), (2, 494232431959198673027073273299011557556029697), (5, 493435922654976071108103150058856191167107083), (14, 625409675376739226989728889284528553101365277), (2, 3652788087152425267324987475660191633049857)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183765272618873061743847846094112360705), (2, 494269183349888870190275533565406387774753025), (2, 494269155851484707389828412867897828225124609), (2, 494268333059355316526903085411327514691832065), (2, 494232433269645157519007699390243463145523457), (5, 493435922636437948730365523291368403491688459), (10, 491781209239780250031090718667383766869283105), (2, 3652789397598909759259413566892097222543617)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269183369359983409781137172395749009328385), (2, 494269155455572071926547806192447483122092289), (2, 494268332663442681063622478735877169588799745), (2, 494232432873732522055727092714793118042491137), (11, 493434561111098273547302692310971952305278987), (14, 625409674297715036075460022730534784685314077), (2, 3652789001686274295978806891441752119511297)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494269155870955820609334016474887189459699969), (2, 494268305165038518263175358038368610039171329), (2, 494232405375328359255279972017284558492862721), (5, 493435889425209167326974304303181257717649419), (14, 625409641939037059951963118342546399467671581), (2, 3652761503282111495531686193933192569882881)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494268333078826429746408689018316875926407425), (2, 494231582583198968392354644560714244959570177), (10, 493435321859132580470250733181343027879416097), (10, 491780188426429416796353796872117309400092961), (2, 3651938711152720632606358737362879036590337)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 494232433289116270738513302997232824380098817), (2, 493404866572764548395370375951958764089837825), (14, 625379730321731865724526287376218570901164061), (2, 3616038921442561624710972716278827490281729)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 493435922655909061949871126898357764726263819), (10, 490648749556417015392949158521084277995802913), (10, 2819948338559634171855321306901370052481313)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 491781209273530179611744186995939604704727329), (10, 1164814905856470497958384997675651573158177)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 3652789417070022978765017173881458457118977)]]
def r0 : ℕ := 2
def P0 : ℕ := 494269183784743732092567347454835455346936065

def RA (u v : Fin 30) : Bool := AdjN.testBit (30 * u.val + v.val)

theorem RA_nbR : ∀ u v : Fin 30, RA u v = true → nbR u v = true := by decide +kernel

def sbP (a b : Fin 30) (v : Fin 30) : Bool := !(v == a || v == b)
def pP (P : ℕ) (v : Fin 30) : Fin 30 := toF ((P >>> (5 * v.val)) % 32)
def pr (a b : Fin 30) : ℕ × ℕ := (tblL.getD a.val []).getD b.val (0, 0)

def okSet (sb : Fin 30 → Bool) (e : ℕ × ℕ) : Bool :=
  sb (toF e.1) && (List.finRange 30).all (fun v =>
    !sb v || chainB sb RA (pP e.2) (toF e.1) 30 v)

theorem pairs_ok : ∀ a b : Fin 30, a ≤ b → okSet (sbP a b) (pr a b) = true := by decide +kernel

theorem empty_ok : okSet (fun _ => true) (r0, P0) = true := by decide +kernel

theorem conn_of_ok (s : Set (Fin 30)) (sb : Fin 30 → Bool) (hs : ∀ v, v ∈ s ↔ sb v = true)
    (e : ℕ × ℕ) (h : okSet sb e = true) : (G.induce s).Connected := by
  simp only [okSet, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hr, hall⟩ := h
  refine chain_conn (G.induce s) sb hs RA ?_ (pP e.2) (toF e.1) hr 30 ?_
  · intro u v hu hv h
    exact nbR_adj u v (RA_nbR u v h)
  · intro v hv
    rcases hall v with h | h
    · rw [hv] at h; exact absurd h (by decide)
    · exact h

theorem conn_pair (a b : Fin 30) (S : Finset (Fin 30)) (hS : ∀ v, v ∈ S ↔ v = a ∨ v = b) :
    (G.induce {v | v ∉ S}).Connected := by
  have key : ∀ a b : Fin 30, a ≤ b → (∀ v, v ∈ S ↔ v = a ∨ v = b) →
      (G.induce {v | v ∉ S}).Connected := by
    intro a b hab hS
    refine conn_of_ok _ (sbP a b) (fun v => ?_) _ (pairs_ok a b hab)
    simp [sbP, hS]
  rcases le_total a b with h | h
  · exact key a b h hS
  · exact key b a h (fun v => by rw [hS]; tauto)

theorem threeConn : ThreeConnected G := by
  refine ⟨by simp, fun S hS => ?_⟩
  interval_cases h : S.card
  · rw [Finset.card_eq_zero] at h
    subst h
    exact conn_of_ok _ (fun _ => true) (fun v => by simp) _ empty_ok
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    exact conn_pair a a _ (fun v => by simp)
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
    exact conn_pair a b _ (fun v => by simp)

end OMA.Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332183.main) := by
  intro h
  obtain ⟨D, hD⟩ := h 30 OMA.Cex.G OMA.Cex.threeConn OMA.Cex.degG OMA.Cex.Csub OMA.Cex.circC
    OMA.Cex.domC OMA.Cex.stableC
  exact OMA.Cex.noVerto D hD
