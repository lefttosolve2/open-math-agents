import OMAReductions.R_Green14_W_3_15_R2
import Mathlib

/-! A compact source assembly of the sixteen midpoint windows.
The cut words are search certificates whose leaf checks are replayed by the Lean kernel.
-/

namespace Green14KernelCertificate

def HasProgression (n blue : Nat) (c : Nat → Bool) : Prop :=
  ∃ (color : Bool) (a d : Nat), 0 < d ∧ a + (if color then 2 else blue - 1) * d < n ∧
    ∀ t < (if color then 3 else blue), c (a + t * d) = color

end Green14KernelCertificate

namespace Green14KernelCertificate
/- Lookup tables for the least set bit. They only choose search branches. -/
def pointIndex (x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x9e717a44734d081756461c207dbd4fcc00293a19c6d1d2d54850329018226b9f00b2bf00530d59ce8b99bca42ba542a8541bbb233805d36316cdb0d7573ea27252ad0385ae9270b1ac2624c2682c6aa10e5e136cb48fd6771000c97847150f7b9627b6d0048e82d89b0b39ba12a62f365acba7a0358349aa7c2a67111d755f4598250a8086b807586f8106651e430084cf7f30009dd95195973b4000213d14743cc30131afc8663f5c87d46276a9944a8cc537b3349c334b281a5dca7ec46d4e41692e0093891fa3c1b9646160558aab9a6e5bc04c0c918db7c78879be02b509002d (Nat.mul 8 (Nat.mod (Nat.xor x (Nat.sub x 1)) 227))) 256

def lineIndex (x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x670149426904968be116b3dd1dc4410366babf892671eb985629975e6bfcc037f1b64193c606d1c743ff9661f70b0671ace03b4634707730bf9ae6d54376dc5172ca4d463d29f94e9487393181aa38c74d32ebba39c43f41e9b221a86b9b914a20e5a724f7f691ac1e490c2b45124ca1687a81348757a1aea2abf2b9e1b585a00071ca8546dc8f6f3116b48a5a8de4276344218842128bfad3a96965219b4727522676eae9529693b6cb5717abfa764bd905d48b6de9d51ed3442764923c59052cd9c92140800e1a0a28a2cfb843f3c506f7055c4b5be704c5ec0c6fea074114ef9e33530ce2ec3a8c4222705314296965f503a936cb0e4677b8d97049e3331527ab0d31f575b55e1d4c28b5d7687811cccb28d1a6b621c0a53376f3b7929be243410dca6bdc84735d2c39cd0053984615ac72f56f6d043ec8e9d42eb620246a3080f9e188d2472075c2aea00258f16c7cc645a996302219355c96d3b2e23d5976b2330818000c467601b77e04aec409a8b6eaff954a31559c4d52ab806103de154a8826e4a24d29cfbe583b68489c2234e3ab7a458c6a8a4a965d626baec167298fe1d04078105ea724694097c141dd4547373ea6e58431d77164e063abcc40acaa0124bc675b0e512889ac1aa784cb6332d71b05c9e2cb180eb6d8fd32c44202b1384d8cbe50656c5241a4a7c89f2651502df6665474496bfc59922aee75890d443284c1288e3819b0b5823451a0377f898f788701af563661924155c25a49498774978b0b63aac85544b690fa8d36e302c00c20c248b27b7217b4021b96bbb0bbef0838c882c77fa566b5cac320872b18af1a7eb794a63157c0638b53040c1c13908589620893a048bfb1a91b4bf9a0676761f4adbadaa6aed0f9b52a019f75093742e86a44ba377366a14a02ada9c24d909b4b45c31f17bd7650681c7927ad62a5adf11e7995729eb1090a69dcb6640eabf0a22d31ac15e60708b9f8a2c070cbf18bbbfaebbd62f1bda7a4c5271f01923941597292c2b930cc698497198f8481858647b7c5d8c6d42d61250a943032507726bb700325465905e0e9c2eb99bea90f0ac561947a29b6bc5d1d3c8d75f4a85116bec8431437615dc6c3759bf9de56dc9e91359030e51e48c39f537563a66c64662136a680ff8dc6870756ef821202c883d7a9f98b9c0bc20092e91820c35251fd8eb16db368526df6ed472998522c0f1ea210699ba5a341bea5c31c01e9920261ef5fdc9b9df1133556a5079bc51a57835507cda9dc779d614ebb45e72170008273625b659a4e55800c732592563c486ae8c4a1f456e817a444bb66578aa7d2e70a16466bd3d61eeae7000bfd0f17e652e8f35c5c934c3797ac6cc16430453b400050c95fc9f555c7d3788e9a208a090b3d9a9a17813f3450208c2c042af1985827329da3fb12f5c784f2319023e619abfecb9a3f9146eb94a36737fb3c2664893296318e49ef2770006e97f234d2d13ba4686b02610e61da5a45ce8b610fa810f21e89fc591035516a15274c4f1514605962224092644938719f6b658f775e82001d9246429018b57093ac70a1bca527e7af37c730f9c7000a03ca36002e064b9ed936269bbd3c69749a619496c5e4bec6c8aad83e6a03a10243053ad258b3852f28818e51f7850deadb99b34b6675f17a25ca43a557906652191c61cbbad0af929995711186d62c0b47fb70b6f567c8f40a984048d36f25f9c3afb4135488033dc6d4c2a9642ce96f9cc6d283a4df1a32406b40f8108c68c5c6861bd57f7965c61d98b43a062bc674da8d84d044acc4039b2f8f0aa39ca17db1cc753cbb3220ab21c224ed7d74db1a05b3a5349b9fac945f9856538c6f89a09c4cc9ac6c0296ba223e3f08232159821734001c05af3a6a6027e5b8aaa8d9a792727e804b42b4c497e8c45648612c84b59f163fc5abc9877598a1885d081a8e6029677729198be0e00e38462204d1842505af482bbac79892b946a676985b55c49d96af923aac9566b3c2127d0e272b67f1f87d27d4ac39f472cbd065744b28e4057c8a7474bac72bc742c65322b151f22da3d1aefc3cb3f331832120a0b6551450b101b7465bbbe86800eb095cc50b941c3107ed2fdcc23021ff6636904757be07ba0f7591326d8819a728a428b70750e672a276c3b023e81f986714803a5a64209c850210c644a8773613798ebee7662a423890ec63c0e0007e51972d075d5e3acf4deb315ae9187d37456c2b3053e4980004b79d10468ab777a693ecb070693cfac9444000793c47312b5ab8501097a03c24a53f2aa73d7d513b4ff8f1c98541a048bab4e3b568b160100830a3b1c86492fa2859bd91f761887b923f457868946439449918669bac47c415aaa400093dca487e45c0000af9b88dd3c414192858e60fc1332b5191b81b31c6c51c2d536471bb30008c16e89f59a51909cbb1b17260167e14450d5e2979688535c7aad780c7d988f46b91d7e1a629aa6f80d6c7b7746284b8c198ce72db108a717e41a8342e169e92f96013425c0760290cb2a6a585763827503ee4af8b090905668dad80c02819d28807a6bd130078eb1d25608f64c073b12ca056a0596f0882184ae02923fe9b1115343c415325c1c4c72380d9afb710477bc2f065851d851c763d513e9ee263bbc556963aa282285c27c11f8a3196b59b911c59a99085c05bf7b77da6d67ad8ac3492bf44c00712a3cc44709e93776c45ac7e56627020359f12d79a1df11c2358007cab6f0507b87050008904381657781fb02e28f75679fb33b553c226a4f997c37947b3e4c89b940a4573c3993351b8fa424b0033c7dbc5f39b46c6dd0cda6a88c95340605bc1120b8954b3bbebb69128ea54f0a03d83285959ec7a13db038ba1876955b3e6d7c0d79291e51891c3ed3421c47c9423875b2222cb3a3c7615089a217fdc44aa0ae4bf610aa6d3bd7f94c8b23a3270e7ae6ff1c27e22cbbb1b08a90a8ca75b758e2c23014189975a1cc3e8a164f99598c07d61b0a736a38f9908ca22d55a22a8ada089a3a634d58bc06aab17f074c000bd84ee1cba2f9a7728b6290c6e2c1b9c106f0319dd0c2bc4789a1fb3bc4e5ff34a4124cf9ab63e6ae3d0a0e237ac82f960e7d85753fd19511b9323da3bc38ebc31e2a23b67bf41e37029773c852bbaa2c04f05cc6f92a030aaca54a4a02bd7b4acc4dc35f77c96d0d953aa9b38812400a4c63e040f80aa24af6696616b811e644d9e447f0d794f6824459a00bd7436c50fc1a1b445865e5317b9d1796fdb5c2ea7df625ac0921b68637a1308a611c6b008354a43c7c9495150000dd25ec668992c75b4b14474bedb06a3a140c790ca18327b12c0a3594bf561a030a223df62412b0cf94c77573a4ea7949fe5a93235d2710a548e04306c98cc3073467d01050c486f0d02d42521e42421ce7fe15538a3cd2ed864629319984c4881cb2ab16a1aab949c4185d4aaebce09202181e2dc526b9794d1ad69270355d43dc45a89b0d4483a94a54b91ab5d731398ac9a1f395ea3e9fb7c618d83f8b38558c39457411fe73577615f9b797825b058aa126f3e309fc43994c1a38d123b5b0c91042db74079cc95a503b16a1c8b584c0571479d8ec7f473b6087b13c949557cae54a3c259382285f58cf74e669b862d860b3d29c56795fac826fb3a2ca84f72b044fc9616e95b4eb08c7ea52c988c56bf74d381276d0540d272e32fab60112de748af0373abe857510c870254853b3199a80a51b3767b7959f942abab74a2fc10b9d0b4d45b14392eb11bbb45997b911088c3db61931539b9ca393060918545834f63b28535529ffa2da4b2c178c806a6ebe6167c7f96a4578a839da4103dcaf33ab40a839bbc705dd4ca3ae11855373336c6a26e03505aa07129b4f10b73363be83cb5f5676600db17f4406db24bb463f233239723c89bbcb89e25931fa009db718c8c6ee31b324cc02305cd3ab3047fa6855b227150440441b41f49754093c17183308e13d09d3c14b2b39188a2e3fc77b58547342f5d318c3b06fac86a384c989d4b1204a941588359b3a5e2abb892ad12159c0664cd2e42055306a9a4c13037bc06999a49711bc02792a154554db2422487c5a06cca772e221b3f973e06cadda0c5ee16a9ad48fa95289b8c2c25c8be4715523618a55aec9ea30bb6a8dba334e44c212e0e590069f86c1077d6aa921f6560941476c14fe15918f8a678d85012979ec108748e1bd760dacb0fb2c670fab8a3d79b678abd9309ba23b13c065169146c30c312973388365204e88072327908ed1eb1b14312f2bc754b8d437d7afa466051e0b8e00096114b6b850033e19c0b25dbc32ba35d09b4786340a6f90346f7f521107f6cabdb62f4a16e4cbd7008c74ac11d97156013520f3618f273146701c6c729823fb20a5f0df9f3be73e791773c69a6e78cd7a52ef2be02d9521c3a8b7ef23649f0bc25d5a8b29c9910360a7470873393f11702acadc21e16819b466609ba6017308c53b7e7b500dc727e34aa35a80133438407725066c542ae2ba75bc5e0837824829b8a99c5a2c80bff2b77b2a3526c34772066facd20d6332cc65e4337cb15345302a7f7b0aa05ad5018be9a655212160f02ae34c8f696bcba8393ca1bf7717d101aa264dd249393bb2627280b707ac1640cc91bbb08bb6ad3096815144e99835d6122668ab5458a406da496a5d3f810623a6b7360b2866bb09baf4bf0510d41622a7c1f4c0b4f45ec540ec94180817465b59d5f229d8a99150f557d31d7a80c5416cb577db73357a91c176ab7b91f686aa594910523b6001b7f0968fc2334011a80677a30e839e6ec14dae601f00087097365196e17c981a8d72a65470675c00f577c2c0d568c7227b600039a7911c19a24ce5cb47ea4294b8634a49935f40d192d4560da403157a768ffabc00055f0bb38345216316186900e0ba7538ee5b00422e543b2b203e368c35c260273f62d52ba12753b1ba483b761d1b428911d575475124d2a81012f6c7341d6f21ec3a7c092065585e9cb0380b269391f0bd525330db35a9c6bc1778e3408268439c298ef3efa17c20831a717e43118861b2a618af53190704f33bb3d70d2295feba91e5c6a623389b0c3e2c24811b4c166b5e5b14b087b4c1a3c6044ab7ee35943227f4be6aa653abbb41267b4b5f6c9ca1124384ac37125bf082e0155eb5f77797690438b1814b501c906135b2fe93f2f35b9063a4d192bb9a8448a3528d09e0afe1cf71a28300b08409a18a725c9d1fc7822e690a48845f64a5f0802cc3295bc8aabc3b131c620009bc32a46a74f114b907ff8f9ba04c78c9a1e976695a1202f1cd43c05757bc552fb805335303a3754c8da2c537ccbc951c7163239266a3569801564821763e182d099a1d098244290cb32b368e1af0ed2864f4385200b048d5a7a893c07ad17c25de8e53a4b876a6c0238b859763410780245c3fc1584b7578d203fad9a2b9429be1810786648e837e273ca299aafa8d74cb9f09d82d907a2a33ce64858d80ba572918a21dec387a0a6c3690c1bf38099205932516919b67b07e9429a4a29a22f3af2789e960cbc662e2eeb7d66ea256b6cb4650455126b34622c36282b9f17576258c66d47685fa4704ccb771295840c119000b2c3d31a6bdf8655d9477af7cad2b4996738bf1b56c0bc279d31b665c888c585437bf36560642c15cbc11128165546ea0349c678436e62ac6e86069732168f98d3eb82f3c353402888185b59eb93327ae307c06e1e14c57de27a86eb967347f395a67a55134f31a42ea486178731b007e6e601626b7703f77a70005f33f5bd4ba8a10afdb8f97fc012a262dbde36d34e9e65fb7ce9e798561304db82b190ee61c8445ec4fa3b82d6bd271d29e5795285bd75a6cf0008c56745460b5b786a32d2b7bc83a9e5fcc4950bcb81e7af22870a81d85f897d92a2bb301a868aa68a0ae5e113356996256547a54e7fc64e6e13bb3876fcc787cf81d94471344ea7f4f536b71777a37abe312878f46e9164652b68386d90f414c862c34b2570cb4a3514693913a39d79e8b2b0339599e5b7a3863904e176a47c43553cb1ec900f639558882581a58a6b92c98792256f67aa5ab6b14e2ca914f986b1750840d4804a720199163b0443e510e1bb2576f457e49a04a82aa737ec5014b68b987d67d69d07226276b4f8bb5614a1b72711a0d8316b058cbbcd8b2c8aca748409011731e1876a8b8b8a54e733f9f221d5a18f5ab429c0e747d2b15e804eababb80009507c18d622e40b815b95bddb7764db497a969cab399d28c4fc19d6403716cd0aa99e4f21db436450218b8349d004b2d683639a7b55bcabb510a58481d2074a5b0c6ac584e5a37080230b3c5b19fa7884128d0b85a553dc97000b1a4192553d4446b5489422b0131ca57435eb43b138df4177c5a4fc8150fb9b5dcbca3c02e348e4fd3375cfb1f16f8280ef5d565a1a79a1041c088ae4bd062c3a2c4892ca1428cb615b7ddc00673479c338788b821c37019e3bf8b7c9195c36361daaf05fbe00bec1dad2a0967635c9349ce1d656b63577eaa55712b8a280feba4599c923fa26064183d1100f74ec5b7845bcf0ea86674413a7c39a4b0f2ff51c00675505a422b740002f87b36c48985d1a1995d73f9c4372b60a8239608d59b5ed093c2f5da6c60865dfa645139408fb3997526f188535893e294a36b038e79b585e36406dafc6ce5680f35897eb4e64fb022b9a4780fd8978e64d688a2f442546224e883213a92ca5a9826d3e94d778708261eade4140ab6611e982652d5813b981fbebaf81a22093a58bdac25bab015ad2a91858c0c1887f7bb3481fa88b341a8fab0a0d54999f0dc9fd81b9890c82d72dd910caeb4593bb8806baa806433d730102ae1ad46ac45d0007218682f5a706030605ef8044f318059258bc57326bd35270ad2b55870496a7ab284da4e7dc5702f7293a977ba000 (Nat.mul 12 (Nat.mod (Nat.xor x (Nat.sub x 1)) 3299))) 4096

end Green14KernelCertificate


/- Bit-mask search for a red set meeting every fifteen-term progression.
The mark updates and packed counts adapt the accepted W(3,13) proof,
OMA.GreenH2Windows, and the sources credited there. -/

namespace Green14KernelCertificate.HitSearch

def NoTriple (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False

private theorem distinctTerms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u + w = 2 * v) (hne : u ≠ w) : False := by
  rcases (show u < w ∨ w < u by omega) with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)

private structure Marks where
  reverse : Nat
  doubled : Nat
  even : Nat
  odd : Nat

private def mark (q : Nat) : Marks :=
  ⟨Nat.shiftLeft 1 (Nat.mul 5 (Nat.sub 218 q)), Nat.shiftLeft 1 (Nat.mul 10 q),
    if Nat.mod q 2 = 0 then Nat.shiftLeft 1 (Nat.mul 5 (Nat.div q 2)) else 0,
    if Nat.mod q 2 = 1 then Nat.shiftLeft 1 (Nat.mul 5 (Nat.div q 2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨Nat.lor s.reverse t.reverse, Nat.lor s.doubled t.doubled, Nat.lor s.even t.even, Nat.lor s.odd t.odd⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.shiftLeft s.reverse (Nat.mul 10 p)) 1090)
    (Nat.shiftRight s.doubled (Nat.mul 5 p)))
    (Nat.shiftLeft (if Nat.mod p 2 = 0 then s.even else s.odd) (Nat.mul 5 (Nat.div (Nat.add p 1) 2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (5*t) = false

private theorem markEq (q : Nat) : mark q =
  ⟨1 <<< (5*(218-q)), 1 <<< (10*q), if q%2=0 then 1 <<< (5*(q/2)) else 0,
   if q%2=1 then 1 <<< (5*(q/2)) else 0⟩ := rfl
private theorem forbiddenEq (s : Marks) (p : Nat) : forbidden s p =
  (((s.reverse <<< (10*p)) >>> 1090) ||| (s.doubled >>> (5*p)) |||
    ((if p%2=0 then s.even else s.odd) <<< (5*((p+1)/2)))) := rfl
private theorem joinEq (s t : Marks) : join s t =
  ⟨s.reverse ||| t.reverse, s.doubled ||| t.doubled, s.even ||| t.even, s.odd ||| t.odd⟩ := rfl

private theorem markGood {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 218) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinctTerms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he =>
    distinctTerms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinctTerms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  rw [forbiddenEq, markEq]
  by_cases ep : p%2=0 <;> by_cases eqo : q%2=1 <;> by_cases eqe : q%2=0 <;>
    simp only [ep, eqe, eqo, if_true, if_false, Nat.testBit_or, Nat.testBit_shiftRight, single,
      Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
      Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega | simp

private theorem joinGood {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  simp only [forbiddenEq, joinEq] at *
  by_cases ep : p%2=0 <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]

private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  (join s (mark p), Nat.lor (Nat.xor a (Nat.land a (forbidden s p))) (Nat.shiftLeft 1 (Nat.mul 5 p)))

private theorem addSafe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (5*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (5*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

private def erase (a p : Nat) :=
  Nat.xor a (Nat.land a (Nat.shiftLeft 1 (Nat.mul 5 p)))

private theorem eraseSafe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (5*x) = true) (hp : ¬R p) :
    ∀ t, R t → (erase a p).testBit (5*t) = true := by
  intro t ht
  have hne : t ≠ p := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq,
    show 5*p ≠ 5*t by omega]

private def base (d : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 75 d)) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 d)) 1)

private def line (n i : Nat) : Nat :=
  let e := i % 218
  let d := i / 218 + 1
  if 14*d ≤ e ∧ e < n then base d <<< (5*(e-14*d))
  else base 1

private def Meets (n : Nat) (R : Nat → Prop) : Prop :=
  ∀ i, ∃ t, (line n i).testBit (5*t) = true ∧ R t

private def convolution : Nat :=
  (List.range 15).foldl (fun acc d => acc ||| (base (d+1) <<< (1090*d))) 0

private def slots (n : Nat) : Nat :=
  (List.range 15).foldl (fun acc d =>
    let len := n - 14*(d+1)
    let mask := ((1 <<< (5*len)) - 1) / 31
    acc ||| (mask <<< (1090*d + 70*(d+1)))) 0

private def hits (slots p : Nat) : Nat :=
  Nat.shiftLeft (Nat.land (Nat.shiftLeft convolution (Nat.mul 5 p)) slots) 4

private structure State where
  marks : Marks
  allowed : Nat
  met : Nat

private def leftStep (slots : Nat) (s : State) (p : Nat) : State :=
  let (m, a) := addRed s.marks s.allowed p
  ⟨m, a, Nat.lor s.met (hits slots p)⟩

private def rightStep (s : State) (p : Nat) : State := ⟨s.marks, erase s.allowed p, s.met⟩

private def Closed (n : Nat) (s : State) : Prop :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 218) → NoTriple R → Meets n R →
    Good R s.marks → (∀ x, R x → s.allowed.testBit (5*x) = true) → False

private def splitLine (active slots : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, tallies =>
    let eligible := tallies &&& active
    if eligible = 0 then splitLine active slots fuel (tallies + slots)
    else lineIndex eligible

private def pick (slots : Nat) (s : State) : Nat :=
  let high := slots <<< 4
  let active := high &&& (s.met ^^^ high)
  let tallies := high - ((s.allowed * convolution) &&& (slots * 31))
  splitLine active slots 16 tallies

private def dfs (n slots : Nat) : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let rest := line n (pick slots s) &&& s.allowed
    if rest = 0 then true else
      let p := pointIndex rest
      let left := dfs n slots fuel (leftStep slots s p)
      if rest = 1 <<< (5*p) then left else left && dfs n slots fuel (rightStep s p)

private theorem dfsSound (n slots : Nat) (fuel : Nat) (s : State)
    (ok : dfs n slots fuel s = true) : Closed n s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let i := pick slots s
    let rest := line n i &&& s.allowed
    let p := pointIndex rest
    obtain ⟨t, ht, hrt⟩ := hit i
    have hbit : rest.testBit (5*t) = true := by simp [rest, ht, ha t hrt]
    change (if rest = 0 then true
      else if rest = 1 <<< (5*p) then dfs n slots fuel (leftStep slots s p)
      else dfs n slots fuel (leftStep slots s p) && dfs n slots fuel (rightStep s p)) = true at ok
    split at ok
    · rename_i he
      simp [he] at hbit
    · have left (hp : R p) (hl : dfs n slots fuel (leftStep slots s p) = true) : False :=
        ih _ hl R bound hn hit (joinGood hs (markGood hn hp (bound _ hp))) (addSafe hs ha hp)
      split at ok
      · rename_i he
        rw [he, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
        exact left ((show t = p by have := of_decide_eq_true hbit; omega) ▸ hrt) ok
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hp : R p
        · exact left hp hl
        · exact ih _ hr R bound hn hit hs (eraseSafe ha hp)

private def red (n : Nat) (c : Nat → Bool) (i : Nat) : Prop := i < n ∧ c i = true

private theorem noTriple {n : Nat} {c : Nat → Bool} (h : ¬HasProgression n 15 c) :
    NoTriple (red n c) := by
  intro a d hd h0 h1 h2
  apply h
  refine ⟨true, a, d, hd, h2.1, ?_⟩
  intro t ht
  have he : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
  rcases he with rfl | rfl | rfl
  · simpa using h0.2
  · simpa using h1.2
  · exact h2.2

private theorem existsRed {n : Nat} {c : Nat → Bool} (h : ¬HasProgression n 15 c)
    {a d : Nat} (hd : 0 < d) (ha : a + 14*d < n) : ∃ t < 15, red n c (a+t*d) := by
  apply Classical.byContradiction
  intro missing
  apply h
  refine ⟨false, a, d, hd, ha, ?_⟩
  intro t ht
  have hle : t ≤ 14 := by simp at ht; omega
  cases hct : c (a + t*d) with
  | false => rfl
  | true =>
    have hmul := Nat.mul_le_mul_right d hle
    exact False.elim (missing ⟨t, ht, by unfold red; exact ⟨by omega, hct⟩⟩)

private theorem baseBit : ∀ d : Fin 16, 0 < d.val → ∀ t : Fin 15,
    (base d.val).testBit (5*(t.val*d.val)) = true := by decide +kernel

private theorem lineBit {a d t : Nat} (hd : 0 < d) (hd' : d ≤ 15) (ht : t < 15) :
    (base d <<< (5*a)).testBit (5*(a+t*d)) = true := by
  have hb := baseBit ⟨d, by omega⟩ hd ⟨t, ht⟩
  simp only [Nat.testBit_shiftLeft, show 5*a ≤ 5*(a+t*d) by omega, decide_true,
    Bool.true_and, show 5*(a+t*d)-5*a = 5*(t*d) by omega]
  exact hb

private theorem meets {n : Nat} {c : Nat → Bool} (hn : 15 ≤ n ∧ n ≤ 218)
    (h : ¬HasProgression n 15 c) : Meets n (red n c) := by
  intro i
  let e := i % 218
  let d := i / 218 + 1
  have hd : 0 < d := by dsimp [d]; omega
  change ∃ t, (if 14*d ≤ e ∧ e < n then base d <<< (5*(e-14*d)) else base 1).testBit
    (5*t) = true ∧ red n c t
  split
  · rename_i he
    have hle : d ≤ 15 := by omega
    obtain ⟨t, ht, hr⟩ := existsRed h hd (a := e-14*d) (by omega)
    exact ⟨e-14*d+t*d, lineBit hd hle ht, hr⟩
  · obtain ⟨t, ht, hr⟩ := existsRed h (d := 1) (a := 0) (by decide) (by omega)
    exact ⟨t, by simpa using (baseBit ⟨1, by decide⟩ (by decide) ⟨t, ht⟩), by simpa using hr⟩

private def prepare (slots : Nat) (s : State) : List (Nat × Bool) → Option State
  | [] => some s
  | (p, b) :: rest =>
    if b then
      if s.allowed.testBit (5*p) then prepare slots (leftStep slots s p) rest else none
    else prepare slots (rightStep s p) rest

private theorem prepared {n : Nat} {c : Nat → Bool} (hn : n ≤ 218)
    (ht : NoTriple (red n c)) (slots : Nat) (s : State) (units : List (Nat × Bool))
    (hu : ∀ l ∈ units, l.1 < n ∧ c l.1 = l.2)
    (hg : Good (red n c) s.marks)
    (ha : ∀ x, red n c x → s.allowed.testBit (5*x) = true) :
    ∃ out, prepare slots s units = some out ∧ Good (red n c) out.marks ∧
      ∀ x, red n c x → out.allowed.testBit (5*x) = true := by
  induction units generalizing s with
  | nil => exact ⟨s, rfl, hg, ha⟩
  | cons l rest ih =>
    obtain ⟨p, b⟩ := l
    have hp := hu (p,b) (by simp)
    have hr := fun u h => hu u (List.mem_cons_of_mem (p,b) h)
    cases b
    · have hnp : ¬red n c p := by
        intro h
        have h' := h.2
        simp [hp.2] at h'
      simpa [prepare] using ih (rightStep s p) hr hg (eraseSafe ha hnp)
    · have hred : red n c p := hp
      have hs := ih (leftStep slots s p) hr (joinGood hg (markGood ht hred (by omega)))
        (addSafe hg ha hred)
      simpa [prepare, ha p hred] using hs

private def full : Nat := ((1 <<< 1090) - 1) / 31

private theorem fullBit : ∀ x : Fin 218, full.testBit (5*x.val) = true := by decide +kernel

def search (n fuel : Nat) (units : List (Nat × Bool)) : Bool :=
  let w := slots n
  let s : State := ⟨⟨0,0,0,0⟩, full, 0⟩
  match prepare w s units with
  | none => true
  | some out => dfs n w fuel out

theorem search_sound {n fuel : Nat} {units : List (Nat × Bool)} {c : Nat → Bool}
    (hn : 15 ≤ n ∧ n ≤ 218) (hu : ∀ l ∈ units, l.1 < n ∧ c l.1 = l.2)
    (h : search n fuel units = true) : HasProgression n 15 c := by
  apply Classical.byContradiction
  intro missing
  let w := slots n
  let s : State := ⟨⟨0,0,0,0⟩, full, 0⟩
  have ht := noTriple missing
  have hg : Good (red n c) s.marks := by simp [s, Good, forbidden]
  have hp (x : Nat) (hx : red n c x) : x ≤ 218 := by have := hx.1; omega
  have ha (x : Nat) (hx : red n c x) : s.allowed.testBit (5*x) = true :=
    fullBit ⟨x, by have := hx.1; omega⟩
  obtain ⟨out, hout, hm, hu'⟩ := prepared hn.2 ht w s units hu hg ha
  change (match prepare w s units with
    | none => true
    | some a => dfs n w fuel a) = true at h
  rw [hout] at h
  exact dfsSound n w fuel out h (red n c) hp ht (meets hn missing) hm hu'

def Certified (n : Nat) (units : List (Nat × Bool)) : Prop :=
  ∀ c : Nat → Bool, (∀ l ∈ units, l.1 < n ∧ c l.1 = l.2) → HasProgression n 15 c

theorem joinCertified {n i : Nat} {units : List (Nat × Bool)} (hi : i < n)
    (yes : Certified n ((i, true) :: units)) (no : Certified n ((i, false) :: units)) :
    Certified n units := by
  intro c h
  have extend {b : Bool} (hb : c i = b) (l : Nat × Bool) (hl : l ∈ (i, b) :: units) :
      l.1 < n ∧ c l.1 = l.2 := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨hi, hb⟩
    · exact h l hl
  cases hb : c i with
  | false => exact no c (extend hb)
  | true => exact yes c (extend hb)

inductive Cut where
  | leaf
  | split (point : Nat) (yes no : Cut)

def Cut.Certificates (n fuel : Nat) (units : List (Nat × Bool)) : Cut → Prop
  | .leaf => search n fuel units = true
  | .split p yes no =>
    p < n ∧ Certificates n fuel ((p, true) :: units) yes ∧
      Certificates n fuel ((p, false) :: units) no

theorem Cut.certificates_sound {n fuel : Nat} (hn : 15 ≤ n ∧ n ≤ 218)
    {tree : Cut} {units : List (Nat × Bool)} (h : tree.Certificates n fuel units) :
    Certified n units := by
  induction tree generalizing units with
  | leaf => exact fun _ hu => search_sound hn hu h
  | split p yes no hy hn' =>
    exact joinCertified h.1 (hy h.2.1) (hn' h.2.2)

private def shortestRows (active slots : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, tallies =>
    let rows := Nat.land tallies active
    match Nat.beq rows 0 with
    | true => shortestRows active slots fuel (Nat.add tallies slots)
    | false => rows

private def rows (slots : Nat) (s : State) : Nat :=
  let high := Nat.shiftLeft slots 4
  shortestRows (Nat.land high (Nat.xor s.met high)) slots 16
    (Nat.sub high (Nat.land (Nat.mul s.allowed convolution) (Nat.mul slots 31)))

private theorem onlyRed {R : Nat → Prop} {n allowed i p : Nat} (hm : Meets n R)
    (ha : ∀ x, R x → allowed.testBit (5*x) = true)
    (hs : line n i &&& allowed = 1 <<< (5*p)) : R p := by
  obtain ⟨t, ht, hr⟩ := hm i
  have hb : ((line n i) &&& allowed).testBit (5*t) = true := by simp [ht, ha t hr]
  rw [hs, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hb
  exact (show t = p by have := of_decide_eq_true hb; omega) ▸ hr

private def maskedCount (x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x 4) 31

private def choosePoint (slotMask met shortest : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, best, _, _ => best
  | fuel + 1, possible, best, impact, overall =>
    match Nat.beq possible 0 with
    | true => best
    | false =>
      let p := pointIndex possible
      let count := maskedCount (hits slotMask p &&& shortest)
      let total := maskedCount (hits slotMask p &&& (met ^^^ (slotMask <<< 4)))
      let remaining := Nat.land possible (Nat.sub possible 1)
      match Nat.ble count impact && (!(Nat.beq count impact) || Nat.ble total overall) with
      | false =>
        choosePoint slotMask met shortest fuel remaining p count total
      | true => choosePoint slotMask met shortest fuel remaining best impact overall

private def batchedDfs (n slots batchFuel : Nat) : Nat → State → Bool
  | 0, _ => false
  | fuel + 1, s =>
    let shortest := rows slots s
    let live := line n (lineIndex shortest) &&& s.allowed
    if live = 0 then true else
      let p := pointIndex live
      if live = 1 <<< (5*p) then
        batchedDfs n slots batchFuel fuel (leftStep slots s p)
      else
        let q := choosePoint slots s.met shortest 15 live p 0 0
        batchedDfs n slots batchFuel fuel (leftStep slots s q) &&
          batchedDfs n slots batchFuel fuel (rightStep s q)

private theorem batchedDfsSound (n slots batchFuel fuel : Nat) (s : State)
    (h : batchedDfs n slots batchFuel fuel s = true) : Closed n s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    intro R bound hn hit hg ha
    let shortest := rows slots s
    let live := line n (lineIndex shortest) &&& s.allowed
    let p := pointIndex live
    let q := choosePoint slots s.met shortest 15 live p 0 0
    change (if live = 0 then true else if live = 1 <<< (5*p) then
      batchedDfs n slots batchFuel fuel (leftStep slots s p)
    else batchedDfs n slots batchFuel fuel (leftStep slots s q) &&
      batchedDfs n slots batchFuel fuel (rightStep s q)) = true at h
    split at h
    · rename_i he
      obtain ⟨t, ht, hr⟩ := hit (lineIndex shortest)
      have hb : live.testBit (5*t) = true := by simp [live, ht, ha t hr]
      simp [he] at hb
    · split at h
      · rename_i he
        have hp : R p := onlyRed hit ha he
        exact ih _ h R bound hn hit (joinGood hg (markGood hn hp (bound _ hp))) (addSafe hg ha hp)
      · obtain ⟨hy, hn'⟩ := Bool.and_eq_true_iff.mp h
        by_cases hq : R q
        · exact ih _ hy R bound hn hit (joinGood hg (markGood hn hq (bound _ hq)))
            (addSafe hg ha hq)
        · exact ih _ hn' R bound hn hit hg (eraseSafe ha hq)

def batchedSearch (n fuel : Nat) (units : List (Nat × Bool)) : Bool :=
  let w := slots n
  let s : State := ⟨⟨0,0,0,0⟩, full, 0⟩
  match prepare w s units with
  | none => true
  | some out => batchedDfs n w 218 fuel out

theorem batchedSearch_sound {n fuel : Nat} {units : List (Nat × Bool)} {c : Nat → Bool}
    (hn : 15 ≤ n ∧ n ≤ 218) (hu : ∀ l ∈ units, l.1 < n ∧ c l.1 = l.2)
    (h : batchedSearch n fuel units = true) : HasProgression n 15 c := by
  apply Classical.byContradiction
  intro missing
  let w := slots n
  let s : State := ⟨⟨0,0,0,0⟩, full, 0⟩
  have ht := noTriple missing
  have hg : Good (red n c) s.marks := by simp [s, Good, forbidden]
  have hp (x : Nat) (hx : red n c x) : x ≤ 218 := by have := hx.1; omega
  have ha (x : Nat) (hx : red n c x) : s.allowed.testBit (5*x) = true :=
    fullBit ⟨x, by have := hx.1; omega⟩
  obtain ⟨out, hout, hm, hu'⟩ := prepared hn.2 ht w s units hu hg ha
  change (match prepare w s units with
    | none => true
    | some a => batchedDfs n w 218 fuel a) = true at h
  rw [hout] at h
  exact batchedDfsSound n w 218 fuel out h (red n c) hp ht (meets hn missing) hm hu'


def Cut.BatchCertificates (n fuel : Nat) (units : List (Nat × Bool)) : Cut → Prop
  | .leaf => batchedSearch n fuel units = true
  | .split p yes no =>
    p < n ∧ BatchCertificates n fuel ((p, true) :: units) yes ∧
      BatchCertificates n fuel ((p, false) :: units) no

theorem Cut.batchCertificates_sound {n fuel : Nat} (hn : 15 ≤ n ∧ n ≤ 218)
    {tree : Cut} {units : List (Nat × Bool)} (h : tree.BatchCertificates n fuel units) :
    Certified n units := by
  induction tree generalizing units with
  | leaf => exact fun _ hu => batchedSearch_sound hn hu h
  | split p yes no hy hn' =>
    exact joinCertified h.1 (hy h.2.1) (hn' h.2.2)

/- The right branch often advances by a small recurring difference.
   A six-bit lookup gives the code length and the offset modulo 256. -/
private def readOffset (offsets parent word : Nat) : Nat × Nat :=
  let entry := Nat.shiftRight offsets (Nat.mul 12 (Nat.land word 63))
  let width := Nat.land entry 15
  match Nat.beq width 14 with
  | true => (Nat.add 1 (Nat.land (Nat.shiftRight word 6) 255), 14)
  | false =>
    match Nat.beq (Nat.land word 3) 0 with
    | true => (0, 2)
    | false => (Nat.add 1 (Nat.land (Nat.add parent (Nat.shiftRight entry 4)) 255), width)

private def nextDelta (palette offsets parent : Nat) :
    List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (0, _) :: tail => nextDelta palette offsets parent tail
  | (remaining + 1, word) :: tail =>
    let token := Nat.shiftRight word 1
    let (point, used) :=
      if Nat.ble parent 255 then readOffset offsets parent word
      else if Nat.land word 1 = 0 then (0, 1)
      else if Nat.land token 1 = 0 then
        (Nat.add 1 (Nat.land (Nat.shiftRight palette (Nat.mul 8
          (Nat.land (Nat.shiftRight token 1) 15))) 255), 6)
      else if Nat.land token 2 = 0 then
        (Nat.add 1 (Nat.land (Nat.shiftRight palette (Nat.mul 8
          (Nat.add 16 (Nat.land (Nat.shiftRight token 2) 31)))) 255), 8)
      else (Nat.add 1 (Nat.land (Nat.shiftRight token 2) 255), 11)
    (point, (Nat.sub (Nat.add remaining 1) used, Nat.shiftRight word used) :: tail)

def Cut.readDelta (palette offsets : Nat) : Nat → Nat → List (Nat × Nat) → Cut × List (Nat × Nat)
  | 0, _, tape => (.leaf, tape)
  | fuel + 1, parent, tape =>
    let (point, rest) := nextDelta palette offsets parent tape
    if point = 0 then (.leaf, rest)
    else
      let p := Nat.sub point 1
      let (yes, middle) := readDelta palette offsets fuel 256 rest
      let (no, tail) := readDelta palette offsets fuel (if offsets = 0 then 256 else p) middle
      (.split p yes no, tail)

end Green14KernelCertificate.HitSearch

/- Reduce a counterexample to the red gap straddling the midpoint, up to reflection. -/

namespace Green14KernelCertificate

def reflected (c : Nat → Bool) (i : Nat) : Bool := c (217 - i)

theorem reflected_progression {c : Nat → Bool} :
    HasProgression 218 15 (reflected c) → HasProgression 218 15 c := by
  rintro ⟨b, a, d, hd, hbound, hcolor⟩
  let k : Nat := if b then 2 else 14
  have hbound' : a + k * d < 218 := hbound
  have hcolor' : ∀ t ≤ k, reflected c (a + t * d) = b := by
    intro t ht
    apply hcolor
    cases b <;> simp [k] at ht ⊢ <;> omega
  refine ⟨b, 217 - (a + k * d), d, hd, ?_, ?_⟩
  · change 217 - (a + k * d) + k * d < 218
    omega
  · intro t ht
    have htk : t ≤ k := by cases b <;> simp [k] at ht ⊢ <;> omega
    have hterm := hcolor' (k - t) (Nat.sub_le _ _)
    unfold reflected at hterm
    have htd := Nat.mul_le_mul_right d htk
    rw [Nat.sub_mul] at hterm
    have eq : 217 - (a + (k * d - t * d)) = 217 - (a + k * d) + t * d := by omega
    rwa [eq] at hterm

private theorem red_in_run {c : Nat → Bool} (ha : ¬ HasProgression 218 15 c)
    {o : Nat} (ho : o + 14 < 218) : ∃ i, o ≤ i ∧ i ≤ o + 14 ∧ c i = true := by
  classical
  by_contra none
  apply ha
  refine ⟨false, o, 1, by decide, by simpa using ho, ?_⟩
  intro t ht
  rw [Nat.mul_one]
  cases hi : c (o + t) with
  | false => rfl
  | true => exact False.elim (none ⟨o + t, by omega, by simp at ht; omega, hi⟩)

structure CentralGap (c : Nat → Bool) (p q : Nat) : Prop where
  left : p ≤ 108
  right : 109 ≤ q
  rightBound : q ≤ 217
  gap : q ≤ p + 15
  redLeft : c p = true
  redRight : c q = true
  blueBetween : ∀ i, p < i → i < q → c i = false

theorem centralGap {c : Nat → Bool} (ha : ¬ HasProgression 218 15 c) :
    ∃ p q, CentralGap c p q := by
  classical
  obtain ⟨u, hul, hur, hu⟩ := red_in_run ha (o := 94) (by decide)
  obtain ⟨v, hvl, hvr, hv⟩ := red_in_run ha (o := 109) (by decide)
  have left : ∃ j, j ≤ 108 ∧ c (108 - j) = true :=
    ⟨108 - u, by omega, by rwa [show 108 - (108 - u) = u by omega]⟩
  have right : ∃ j, j ≤ 108 ∧ c (109 + j) = true :=
    ⟨v - 109, by omega, by rwa [show 109 + (v - 109) = v by omega]⟩
  let l := Nat.find left
  let r := Nat.find right
  let p := 108 - l
  let q := 109 + r
  have hl : l ≤ 108 ∧ c p = true := Nat.find_spec left
  have hr : r ≤ 108 ∧ c q = true := Nat.find_spec right
  have blue (i : Nat) (hip : p < i) (hiq : i < q) : c i = false := by
    cases hci : c i with
    | false => rfl
    | true =>
      exfalso
      by_cases hil : i ≤ 108
      · have hidx : 108 - i < l := by dsimp [p] at hip; omega
        apply Nat.find_min left hidx
        exact ⟨by omega, by rwa [show 108 - (108 - i) = i by omega]⟩
      · have hidx : i - 109 < r := by dsimp [q] at hiq; omega
        apply Nat.find_min right hidx
        exact ⟨by have := hr.1; omega, by rwa [show 109 + (i - 109) = i by omega]⟩
  have hq : q ≤ 217 := by dsimp [q]; omega
  have gap : q ≤ p + 15 := by
    by_contra bad
    obtain ⟨i, hi, hi', hred⟩ := red_in_run ha (o := p + 1) (by omega)
    simp [blue i (by omega) (by omega)] at hred
  exact ⟨p, q, ⟨by dsimp [p]; omega, by dsimp [q]; omega, hq, gap, hl.2, hr.2, blue⟩⟩

theorem CentralGap.reflect {c : Nat → Bool} {p q : Nat} (h : CentralGap c p q) :
    CentralGap (reflected c) (217 - q) (217 - p) := by
  have hp := h.left
  have hq := h.right
  have hqb := h.rightBound
  have hg := h.gap
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simpa [reflected, show 217 - (217 - q) = q by omega] using h.redRight
  · simpa [reflected, show 217 - (217 - p) = p by omega] using h.redLeft
  · intro i hi h'i
    exact h.blueBetween (217 - i) (by omega) (by omega)

theorem progress_of_centralGaps (close : ∀ (c : Nat → Bool) (p q : Nat),
    101 ≤ p → p ≤ 108 → 217 - p ≤ q → q ≤ p + 15 → CentralGap c p q →
    HasProgression 218 15 c) (c : Nat → Bool) : HasProgression 218 15 c := by
  classical
  by_contra ha
  obtain ⟨p, q, h⟩ := centralGap ha
  have close' {d : Nat → Bool} {i j : Nat} (g : CentralGap d i j) (hj : 217 - i ≤ j) :
      HasProgression 218 15 d := by
    have hi := g.left
    have hg := g.gap
    exact close d i j (by omega) hi hj hg g
  by_cases hsym : 217 - p ≤ q
  · exact ha (close' h hsym)
  · exact ha (reflected_progression (close' h.reflect (by
      have hq := h.rightBound
      omega)))

/-- The common translated window for a fixed central gap. -/
def nearEdge (gap : Nat) : Nat := (218 - gap) / 2

def windowSize (gap : Nat) : Nat := 110 + nearEdge gap

end Green14KernelCertificate

namespace Green14KernelCertificate

def gapUnits (p q : Nat) : List (Nat × Bool) :=
  ((List.range (q - p - 1)).map fun i => (p + 1 + i, false)) ++ [(p, true), (q, true)]

theorem gapUnitsHold {n p q : Nat} {c : Nat → Bool} (hpq : p < q) (hqn : q < n)
    (hp : c p = true) (hq : c q = true)
    (hblue : ∀ i, p < i → i < q → c i = false) :
    ∀ l ∈ gapUnits p q, l.1 < n ∧ c l.1 = l.2 := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hib := List.mem_range.mp hi
    exact ⟨by simp; omega, hblue (p+1+i) (by omega) (by omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simp; omega, hp⟩
    · exact ⟨hqn, hq⟩

theorem shiftProgression {n w off : Nat} {c : Nat → Bool} (hwidth : off+w ≤ n)
    (h : HasProgression w 15 (fun j => c (off+j))) : HasProgression n 15 c := by
  obtain ⟨b, a, d, hd, hw, hm⟩ := h
  refine ⟨b, off+a, d, hd, ?_, ?_⟩
  · omega
  · intro t ht
    simpa only [Nat.add_assoc] using hm t ht

theorem sharedGap {g p q : Nat} {c : Nat → Bool} (hp : p ≤ 108)
    (hq : 217 - p ≤ q) (hgap : q = p + g) (hg : 0 < g) (hg' : g ≤ 15)
    (h : CentralGap c p q)
    (checked : HitSearch.Certified (windowSize g) (gapUnits (nearEdge g) (nearEdge g + g))) :
    HasProgression 218 15 c := by
  have ha : nearEdge g ≤ p := by unfold nearEdge; omega
  let off := p - nearEdge g
  let board : Nat → Bool := fun i => c (off+i)
  have atLeft : off + nearEdge g = p := by dsimp [off]; omega
  have atRight : off + (nearEdge g + g) = q := by omega
  have hwidth : off + windowSize g ≤ 218 := by
    change off + (110 + nearEdge g) ≤ 218
    omega
  apply shiftProgression hwidth
  apply checked board (gapUnitsHold (by omega) (by unfold windowSize; omega) ?_ ?_ ?_)
  · simpa only [board, atLeft] using h.redLeft
  · simpa only [board, atRight] using h.redRight
  · intro j hj hj'
    exact h.blueBetween (off+j) (by omega) (by omega)

end Green14KernelCertificate

open Green14KernelCertificate Green14KernelCertificate.HitSearch

namespace Green14Gap1Window

private theorem widthBounds : 15 ≤ 218 ∧ 218 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(108, true), (109, true)]
private def cut : Cut := (Cut.readDelta 0x79516a724b76546f594446988941584e8c927f52555f7c4a7b7182667e5c5764617d5b5a6083505d6374567786805e7a 0x0 219 256 [
  (4093, 0x4a830a8beb01059ad36135499d682bc3fc53c67cc9ed3e7bd923f01a448f87ca986b39f1d915b32cb69443eab1530ed8621f6b5247cc1a7c4b654a61318ed1af2d3f99614c65363e89bdb64fe532d88f9b4f04d9615696ca626f55d157996d9694c652532247e334ff08a76c9fce70cdb3b299b64fe5323f06f9ff44e7eec53f50f28794d4fecfa57ab79a9b0edecc3299d04c33a3be4c8768be5335b0ce921ef25aecebcc71fc17f4ef22f547647670e04e7d864ba4631571f70989790fa2a7c344a90ee3f856090fd10ace7d91990fd37c31ec0f41e6c632b7a6f2a53ef7ab17036e5c390fcd643f9b72a52c88e2b4272586c9bee4d12761586d03d906c764b3589326644742745720d56eb2b0dfd849945715343689564b73da47ed96c0b0329b915867df6034995c41090d92c76040b1d94cef229c0f1ed4fd99e30ecc8e636048935d11c57c92f0cab6da52db1207a2fa17a98abedc7c8af4c8b09b2d280c360c4619f1d749bec07885fc6dc7bd66db25aed578ecbc15a13a2386c4fd836e5f7864574270d8944344a139890cc5c29586d11cec3b0d8933223894271aebc88e2b1a2515c1613b9f1ad4bedc9140f1586d92ac99c8eec62b23b88d15d2dc562bc720cc65437123bb1723f91234b20c4ce7dc40e4b458af12173172188c8ee9ae4b352bab353175d84d8bd63047ac63ee4a133aeab2170a54464341e9b47),
  (4092, 0xcbaccc90c71ca8a67e844476c3b4c40cdbb0c47fd3f94f96daaede7d62ac87cc640e49ea7c16f35db526f2db4f0d129b02a7d394d8cc68918d15c152e84b90eda668ccc89fde6769b4e4d3a4490669482cfc699cfd233123409184654a6c0be466559a7a4cd0df96d26ab34f245294d8cc0b912348c4c4df50f18bc478778a7829c861329f13717fa1e0a717f0994f9af26f49d9f47f191da3d6dd0c14e1de26e4317f9be133987dc65d664309c9a93dcf4af12cf1e9f9a24fa479ad0bd1bcd0da23586c892ccc8371bac28ebcd670e135491c39139f25827a635f1988569b8dd7d21aaecd3c194e594c580c5271c7bca50b91fb575b0e53ad96953390bc931cfa4a381e2436a822acb5ac4268b2ae501857b01aeb4e28ed0e4b5b9dd79c0549d3dc04364ebf293937d61d5bc14f7138be50b388f86ba52cc2623e8cabea9eacea2e6859c1ae11e2cf463432e38e435991f1596ab8a311e1c714f0ef997949432e9317f548613349486046955996723bb8c0647c45e3fe3be9324f1af43c4cedb4a0d59a532e434df761cc2604f755c06b8db839ddafd55e5013d84ce656878e779d763de2f27ba939aa33ee35fcaa32dbac3ab7affb0bb23a9fd0f08facce1d39c73eab86dd6b6c35c7bccfc27f3baf3aecd3c5e351f808abac8fd2e3fcd82655bae54582b69b8eaf2c2b6986c6b8dd706020b3af35aa058a26f02f71641b),
  (3208, 0x26ce617c29c49106b8d398138e6bc64a4e9b1c72269eca4e4537e8c494fd37dcc08ef09326bf0a75577269ec1de9b2238e244de8c09ccefa4c24c9ec684dd55c35e8c09cca78b3ea1ee491a7b03b89b937c4adb8d7557a33204e647c5fccecc6af50a2c0b146341dac969d7a84cd1f8b4ebd42663ccb60b1569470a242b429d7aca18d4105019d7a660ab4eb26ab4f333f0596c545378f509d640b45b1e40b45b16ab50a26596c033af42d16c4eb34f3af7524c8fc8c20969d7a2342033394627da57a4c06e315ef205865d662ce3ee2a17ad49316a150a20a84e88c06f4cc49b8c53af50b200c46163b16c469e2333fd4634a03630917fd054f829f030a8569d6a49aad02ccfc0c0b6a286c289681669ef329f2d8a05818166b4d88dde4b42a13a233300c2a2d8ad6a750d245b16a226b8494b678e69e7b72e8e9a7bcc9fc160609a8c709d0ab595411886545e438e399f70b6f97d85d3de8ce67bb328ce686527399ee52a884614cc67e842ad64230ad493533f42037a2304d5ead4223f0336c8c8367e5990ca99122d220d2fa24723)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 218 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 218 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap1Window

namespace Green14Gap2Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 218 ∧ 218 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(109, false), (108, true), (110, true)]
private def cut : Cut := (Cut.readDelta 0x35240c610b4426394e023e3c763d063f201e471a180e0d271334302a36322c191608002e2b40310a0728250110041c22 0xe0120220020440120220020340120220020640120220020860120220020440120220020340120220020640120220020c6012022002044012022002034012022002064012022002096012022002044012022002034012022002064012022002 219 256 [
  (4092, 0x824630e7394ba123181b07bf8aff1e1ce73ffe67eea2c3a2a0c65640ad1d2dbbdb1adc12838ce76dc424665096303efc47f847c1ce739f7c12333048c6047fb9a677028b9f95fbe12a77115db8b28a26f711441f7ec3b0a3d37b812938a2823195dab35b82f097bd781afd7acef11df9ebf247e16fc19facdcbf019facd2bf5ebc4d7ebd7af397e4af78512b82e079fc632df3018c67ce7cc65be6318c5af58d2fd87fa97f16fe0ffdaab248e633b7e07c51f8d7ffcb7f83503f0e719cff719e1ce339f3c39ce3c0ae7fb8cf0207e14ce719cff719e1ce339fee344c49173ac771690437492453ee085f0909d105e1207c2480f07cf8abf3e248ffe2d1c70bc4aabfad7adf70319f3e76fc65ee8b5ac25bbd6b79c4770e9248843913fb827a89028fde8a78490661dc24825d0924221bd6621a0a1f20c13d249430739c4511d3fc106a48c32630617d85ad612b21bf7ac3e339c1fdf006fe8b6ffcd1f987f29fe3efc6ff8a7f037834bf61fea5fd0ff9a7f07f7c28a7804982484a4833e7e739ce5beb6d0925b7607396fa520e7ffce771c8b439c07d179f5e259bee501e3c4b9ce1972c742b248d4448d2fd69fa97f43fe78fc97e44a41be8163987297719dbf383c4b83c4b84c6bde1808ff8f7f19fe29fc3ff857f6dc47e0a7f0ffe15fdb6fdf983f2b7e38fc5df8490466046bf1783ce318c0bc110fc197e062d6d27a37),
  (4092, 0x38fc4508ade422a7909244a297824947c0c9fe11dfa13f297e48fc7df83b34fc41f833f0ad8d9af795c004341fa23f207e0f141e124f3e7e0c967bf8318a0fcf9f3f207e24cffcf079f3f00ff3b3dfc19ff819e03dfc78d33e319e7ba6318c078f1ea0fd1df9f3983c78f4a7e82e60f1e3c783d41f9f3f1e3394fd05cc6319e782e00ecf3cfe43fc63f85bf0fa6c9318c60cedf8c636260c633260c6318c08af81cff1efe25ff1e73fd266980f1e74c633b7ea4c18c69b318c60319f398c60457384aee228aca25770a28586d0f8c61624bee2c2416af03189a11ff1efe2efc53f87ff0d7e15e87c497e88fc5df98c4ec59f3e1345ebd05f9cbf2d7e4afc2636e11209a205df98e092661598480ecf1e73fc7873fc65ee78f078f39fe3c78d76945ebd6b08bf8dff187e29fc29f837f45de050adf91ff2171b70adf947f23fe219a17e3dfc25649933fc23079e7f33fe0c67ccfd57f0abcf0964a132efc3f7e77fcc5f953f26fe3ffc3b294f7002a12483fe0e7092490739ce3758ef81e0c2bcfe5efc63f8f082c5bf13092492433ff59fea5fd2ff9eff2ffe51fc0637e095e42bc0bdc124919c0e7f17f4417e3cbdf83244678f179399e293c78894902c955c10c45509201c24922da24823246c9000ccf925bf5067c98e0e739c197e63718739ce73b943818c4eb4187e1cfdd69248d82b2111f4870af31873825fc6990c1),
  (4096, 0x1e55fde9e074f1e79fc7957f1e0f1e79fc7957a5926ff871e2f45b807fa9b9c67feb3fd4bfa5ff3dfe5ffc6bf90c5f96fe1fff1e3ca5f8dff12fe1f3e7cf3f987f12fe0dff2a967651f8339ce711c59ca1a96624db71794dc5ac3bc5791fe2492ac7bf1203bfb974ab14fc5ebd7987f0adebc237817fc5f7eb1fd2ffa2bf3efe63fc0897e0dfdcde07455ce37d90f0ffc0f8c632af318cedf9f01da436603c49e3cf3f99ff1e3cca97e0f1e79fccff957f21fef6984cdc0627eb6fc10fa8fd35f83bf1a5fb13f5b7ea8fd35f94f523fc20f1617f02af23fc498e7e2491578af7efc189fadbf547e9afcfdfb523fc39f8c4fd6dfaa3f4d7e7efc39f8a8fd35f9fbf0ba8afe2f5bed4ddff0627e0f1e56dbf168ada8fd35f9fb91fe1cfc627e073847ab6df8b456d47e9afcfdf8515fc1cfe330efc0ae27eb6fc5a2b6a3f4d7e7efc39f94c1ff02b89fadbf168ada8fd35f9fbf0e7e53d5a7f1652489fd8bf0a4900c67f18107e1bfdea313f5b7e2f5853d47e7efcc5f873f151f9fbf317e17542922aba35bfc243dde4107ee51144b0d2161e2a9f810e4849e70907c870bdac23e89249087c2c91ca1f18cc65687ce7387fa12b584b69086832fc6632bb537f10910e1265c2096d584f37124821be0c0cf9ce0ac1859f587c53d58246b2c50e739ce705bcefda7ff8741ce5bf05afcaee42caf2bb908e9123bf094fd6b59d3aa7),
  (4087, 0xd6f147ebc5e28fc6f31df8964a9e0ff122cf78fc4b48a9caff0a273a41cadd0f907e0748cf75f8bc51faf735ff8bccd27e09ff0cfe12f33f8bc51faf731dfa0ff3c7e2bfc62febafd5ffa93f4cfe8efd07f9e3bd8afe2450c4fd6dfa33f3f7e2afc2c313f5b7ea8fd19f9fbf157e532ff0c0488ec25968492f342490284a6285240b45993114419fe2efc53fbce69a228833910f89a0f7020b42447604a5487c0a129565a1039c0c846ac2cb419f95040b4484680f3cfe55fc78f129240a10284ac8133e844651265a0a52297b42b27b424818249248bfa15929885a023485265a279a1273424ac9ce16b297eb55c12490631af7052fc81f8c6042d162d67bbc5ad614f78460c5fd16eb42d87390bf19fb16910e708ec39f18bf9e7e07c6375de7d60c49f9f6b607cacc57f29d185a2c5af51d8b51d8b5ace7787c2d832c7e40fcf8c2de0c67c686c2c7e40fc60d7ac8da98d4c4599f4360c676fc61f6ab1fa93ae809afcf9dbf7a684c60c6319558fc595958f52d981ce7392d587d6b5e252dbe113f1ffe3afc6bf8aff17af3e2487f0bfe12fdc9833ec4c014fe1afc6f267c664c19f622a005fdaa5fe1cf88d07f0627eb6fd35fa33f0e7ed4cf94cf3f018d3fd89fa9bf4bfe88fd26e22fce3c60f7f2a89e0f18f38f1822fce3cea2f3f8718f3e0d3fd89fa9bf2dfe9354c89e1c67c78c388bf1e75155fc52783c79e7f),
  (4089, 0xe1445937c534dc28a35b850b05a2c9be29a6e04aad4514d370a28a69cae042f085923bf107a241c074b2229ab449206738d8c94762381b5125f40638f1387c6060951ab35c228ac8566b45fa6e011947c1c241ce35b5688a160d6db1a38483e83477d164fa0e0e706301b899fd1dfa0ff3c7e15fd0b9c527e99fd1dfa0ff3c7e57fc2bdc527e99fd1dfa0ff3c7e57fd0b8471ed439c28a35b82370a248ee70d6eb511406d4125f50bc11feb3b5e73459f5ac0a2f4440dc51243e83dc085e0238f031d7824323683d1240ce77dc838483e3ce1b80dc1a1452701bff32fe56f0739d6c2c170c3716bc16800fdac5677d12104e125806644d011de7c36e0c6fe16b587bbd9787024cc0a8b5817fdcdaf3998463232a5063ae832a46d1144e85ac16a060ca9486dae060c4af7e2d7af5e5330d66146b30bdfa93180f42676fc65efd483a6e09070815cab449048ae063f8b3f21d1c24829f877d0a4930e02479220ae0e738f41c122bc341259085fe42490b7c1cac024fc6df7eb1fd49f9f7f31fe56fc79f832fc51f88ff018af82324568464832132b37f04856467ec63ed0a48824fc3fd7d983ce739ce72a831ec1c9c04476b245eb5eb0974447e7efce9f95bf177e24fc6de12475d009c97e123af11f9fbf177e2d784c93f087e11e7e138b2b817af207ebccd27e0f3f1afe2efc29244b27fc33f828fd7b912f33f8bd7903f),
  (3384, 0x6ff8f426306ff8ecd3663012fe1513fc1da26044aff0cfe044aff0881baedf8d89833b7e31993015fe0f477e3ce7c67f057f83d1df8f39f0375dbf0631a6cc601119fc01baedfb13022b88b3f953b87c06ff897f426319dbf526318c2b82f247318c676fd49d77001e722e7f8f02af825fc2a96895fe1cff1eb5d300f9f3e7cfa6e47f3cfe31fc4a895fe1cff1eb467f02257f80dd7c0f89b25fc3e5512bfc3e7cf9f3e9b19fc39fe3c2257f826cf477e3ce7f8cc0dd303e0f1e8efc79cf92fe0c67cf9f33f4b2bfc33f83ce7f8f063f8952caff079cff1981ba6117f187e29fc37f853980c1e3d1df8cccf8c67ccfcaff078f477e73fc7833e319f33fb4f0e7f8f0f897f1adfaa7f4d7e8bfd2a257f87cf9f3e82e06781c63ce37ae7f8f06b7ec7fd71faa7f4d7e8bf23f9e7f18fe2544aff078f477e73fc667873fc7891fcf3f8c7f2369aec2e7114576e15bf4576e228aecdfb80c630ae228a25770c9f83049897f38253c12fa789707893503f18c6103f18c08ae228a248ee067fc87f87cf9f477e76fd098fef4cf8c630ae22892399b803ce7f987f5af825fc766318c625c5851ea257)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 218 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 218 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap2Window

namespace Green14Gap3Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 217 ∧ 217 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(108, false), (109, false), (107, true), (110, true)]
private def cut : Cut := (Cut.readDelta 0x4e274c2f483e3940b03c382cada465141726a13b201a8f9829449b7a594d568995aa050b1da7419e8092777d83231174 0xe0620320021240620320020940620320020c40620320020f60620320021240620320020940620320020c40620320022460620320021240620320020940620320020c40620320021860620320021240620320020940620320020c4062032002 219 256 [
  (4096, 0x71a8d4e039be0d65341fc4e307f82d7094890ec39ceb3a7bf1a873b0bf3a7bf1a4b82c4f7e3507f0e9efc6c2d6971809248acc41fe1341fc3a7bf41fe1381e13c50ec2fce059efd07f89efc689de00d4dfc1e13c501a264c1b812dc3a01d8b5c3e3d2cf7e2583fc25221b833efe94cec3889456de7bf0925792e0ff0922cf8d45b7490ec59d3df8d63b00f967f0b01541ced9efc1a0cbf8544c1fe0a6c4937f9144b87c78f124dfe4537f13dfa0ff098ae1f184537f187c61316c3856de7bf41fe249bfc8899dbdc03c1a219e7c4bce98b248983248a0fe0f1e7c6308ca2a0b248c04e0e3248c0f1e7dfc695f0631e7dfc270b1a40db0a93ce8a608a5e76c3e7dfdac14725c0f1e7c5e74f0972be0c63cf8bce8dc222548a57a2a2248a50a98232a4c259b0313660d10e57f114afe74c2564e988a38c9d3c292239a4f1681e3c7720f8ee583c7668a81d2f284d890f1b0818db42490c692608a7f8574bc1e877f8550e4980b3f857425bc1e877f8550e49434063c631e7c3687cfbf84e11475e48c1d14bc9141a412ec7895dbc48a981e31a57f1893d3179d9505ad10dc1a21c10ec76b6820570c6ea7e24912e121e3605e84c2f44b70bd12dc2f44b7057a1262f44b669882a60634b78b48f81b82a1530892a512f28724adc04dfd6c85a8921dfe90548a6055054a25e5095b3c4443bfd20a60f47d05503c6b49754c8c3ba87),
  (4096, 0x22c912a981e31e82a49c61202de5054a016f282a495b41a57f32fe3b45e4847fc53fb143e3b45a0a93c138b834afe65fc76f7070b10d20e0ff06906e041fc2cb0e706eb1128ea5c214ff1a63089bf8552f16877f85483174936e6e04a6852975e224a4a50ea539bdb82d407937f0262bdb895fc613b12486351683fc191ff4c513f0a9b12254bda2d07f9c09bad62490c6bda004e0278b895fc64dfc616c454a229fe1526293414ff1adc5092a495b060068e6b3f84a4e16b2129324c0a934425270b226d1657f008a1f7f5aa778146b30a982cfeb7131647fc2938591fe30b23fe30a4e62834afe32cfeb497011f2a89efc16a7043a15370eb39d695fc1761d6b39d2bf84d6168927a4d80dab855c12dae0cf8f4ae1249242a6432bf87cb3f846d711513b022e397168645c5812ea025e25272bf89124d6e25a48791b0e7388657f10c885b1b8034c5c83f841fd3183e34c512e059fc698b907f083f8581e7c698a25c06152bf40c2a12932657f04c60698a25c3ace739d2bf84d61761ce1f185712b84a432bf873bd13b068e840347287598e4cedc02cfe160b3f855048ff9cd08ff9c4a9b8146b341293425270b59ced95fc094ef07997f1853078cb3f8582cfe30a8970253bc4afe0bb0e74afe0b47a4d8739c252195fc185711513b0e708b84a4e57f08b8921e444cedecf0068403329a0fe1f3e12e5b043c06683e9538),
  (4096, 0x24595fc2bc834c5cc2e01a27f1907f1817544877f834b034b8de44878f41f1de284e892329b41a5a0689fc63c77614b2448b09036a83bfd31bd100b684ada0d2bf997f1e0d2bf997f1d8a835418eff637908ff8a7f6287c768b5a12e0d2bf997f1dbdc19b001ee87f32feb5c094d1ff225c446137f0af689f813714ff9ce0544fc099dadc03cf8a60a91054beb0a982a410f47396b415362f39c92a4540a942a522f5939addb00b56ec257e49132bf844d8b20fe3116630bf53fe0bc5c5a57f58cd8cc1814c3e3414c1a0b2bf8725b3c2514cc44a299e293b811d6d88628d4e0ff0624aa6e041fc2c05bc09a1ee0dc5ad07f84ec5ad07facc6e08e76b13183fce0c09a0fe15c09d8ed6e0414ff482a2657f1112e04a7107f39b88492a30fbf84d08c09bdc1b83cfbf844c38ce53bfc089b08995fce710c09a0fe25c38cd8d6d039f1dc85924244a16ed83198b24826096d4cc1dfe48b1dfe44adaa0c003c9bf8544a27e701a630989e4830a9342dc5078525c1e7c76f700e5edd78879f4151ca247c7363982a394095fa39c21e8e72d63987361d125c8a839bd6394728e50af5939addb02d95fc457a0dc1e1f5bad9c16c45aa5e139ca5cf4445aebdcd2e0d2bf8cb3f8c5eb2152e76bdc096cafe2239bc1306e39b1cb8863098c72054244f2b700d13f8c83f85bc43bfc2a152890f1e15331444919240b4a0d2c2a60a9b08c9),
  (4085, 0x214c1cc668398e2b08683a494a30167f5ae74afe167f5aadf8f58e0e117583c7a2e0ff07997f5aadf83c8b19e0cfa11430b5923805b15a205c11ae2b381b05c43d054c3982494324bf06641b063c7a2e0ff067c78c38f20567f124bf440dae090a215a221a24f64bf1233034655710f06361158434467bf10826681cface6330e9efce7c4dd8ccc245a1e80a15291ca12932b95fc384915d8f60ff0598448872bf8f5204c2242b444347b25f84c82264adb8016d030044add3fe112e2d711273d99c11924896b4b048a84b7046494b5ee00895bb08995fc2489b1123173db98cc0e7b856fe3c63c78c2deb073d983416121bd4b804c56e14ff9ce33819c01547bb1073dc37a6a300334227e3b0605ae2d708cf689f8ecc59d63b8173dcc70141c2b7f18f1e36b083b0f7033581c2089f8ee089f8eed0841c6b3518019a060e70e33da27e3b819496c257f5871941bac77095fd67319892180d18081839c3da27e7089fa12b7004babd11684a225bb4c4afeb3849f63b806d5131bd11684c15e88b4256d0a684e7b8380b724343518008956fc53fe0b5b408973913f3844fc912b60c0b10d8a2d25c5eb225c233da27e04dc53fe112e7227e3b5b8205bc891f5a0a8536814ff0b015d6448f8f0a8942429b42bd64e6b76c0112b762d7922657f01b144d84825c45a139ee0dc5a57f58cd8e161f859fd690bcaf244988e5792),
  (4091, 0x8ec885d3c01708612bf82cc490a0d4247910bae14979d04f03a192bf88568494f51257f2450e9ea13a57f3a089b8004c2721395075306512a78f0a06b4929852890abc328886ebe24b41ce95fcf82d2cc490b181b1e14298933032525f911aa9bf87c784943984f0a44acebefe24b4afe3d544edb01e901b10e6d206b3a0c09efce138384ec38ce41ce33060f9f387c16e1cf9f384cce4054b89221cafe152f84a4ec39d673a57f3e0b33308aafd20290ebb42a5c43948e614477a849277a9702464d6b112912977073e7ce719c29828ea6c27264d45c0490a24805c2b44434493d92fc49198392525f9142710a92fca8280b5c79570e4b71049428760d2bf997f0695fd17ab892d606e0b3fad4323806d4c60ce4813072fa0278963414a5f119e21a12171082788427890c1147a089c0b440d892fc0d831e7dfc1e4757125a1e2d65ebf08f64bf1666205c18c404f149f88df7f07a20537f049cb280ea6681c953c245a1e80a87309e244af1af8221c3d8ffd0f413088868f64bf1224cc1497e450a4bf2a0a6fe1f1e1484f0cbefe043525f9022660f0a4278912bc6be257f404c086a4bf1224cc40898a607c78c36e1d1487288aed1ca24caec18f1e65fc1e3d17ab831e7c44b59fc1e7c367831e4757c50fe32cfe23e54f143fa2f5b063c58d3c38165fc18f1e8bd5c1213c5e35f112d67f0791b58d04348ac2434470bf),
  (4094, 0x207a0a9873049286497e05cedb00a4cc194f5310d13844a9988557e75c893df9d8493df8c0a70e8e43b03028953304b497e06079971128510ccc243497e051128493c470ca21998433260f1a1890b2a67815a25b8492d17924b8273924b448ef498b7018c79f095e7567f06318f3e12bce8deb030e988c9e12bc6befe0c631193c88ae0d4f1848acf0af1af887951b406d4c61d31e2465f092bce8db83184a24572bf834afe546e03e31a57f164b1b43e45c3e318f3e1b83e318f22e0c79f163ca8da1f18a4c79f163ca8dd1a03cf9170631e7c2579d59fc1e7c37ac0c6232784af1afbf8318f222b831e7c2579d59fc1e7c362a0c631e7c1ace8db831a57f12bf951b254df00f8cf88ca287c8a9de02330957c4bc69e0d1165fc3e33e2327a2cc3e25e34f458ae0481a1fc18d3163caacfe20d6f95b50612a6119c957c252f1a7888d1130a3ff25567f08857085725f84a32865036adb031888c640be2464f111a0ca26223c8159fc2215c215c97e19881b502409888ce481a1fc18d31287f2a364b809006168470ad0485492fc2519446a6e223db219445648a1d1497e44685672a0c006243e051695fc176215a22499424ac9123b0490a00b85688868805c9ed89215a1ce95fc170724a4bf22aa200c25a40616b39cf9f05cf497010130903a98328906327413063281a7bf3a9069efce8263c21d4a41ad248d688f88e11f),
  (4093, 0x9cb8492bd7761ce758f4d633b3c12061612490aec7a6c05684d894c0d2de98d80af284c81859034927a612cdb121e36002930bd21302608d2130469093125824534c10d54ff18580a8e607a530f8f4a89249368e61c93020b3fb553fc62d15c4303cf8f3eb4c1e7c79f1ed507a1886c62358a851ae12bf8f1e3b26044343eb50f8c2987dfcfad44358c2a84afe3c7852598053feb19c24862b312bf87356fcc70d30199a06f4c6d8113f1dc8680a6c0a7fce7227e3b80890b84418c2a24c08995fc3985c0d258b2448a6c0112e7c77056fc7704688318544c257f2b7e6330692c122987598d58009c137f0b8a2c63612bf8c67c614c1a57f18f3eb609ce884ebdcd2881ad8c8630c62218c2a14ff18d31a50e57920d5492603efc912e2244b82dbd10630a8995fc39ded895fc26c6c82e01f10acf16b2262c96368319f06b49242b7c4579d1b818cf891493678702622bc6046d143f8864b311ac6e03af3a87c78462cf0f8f18b258da1f10adf0dc1f1e30db9a096489e1f1e32cfe24dfe44543e7c3707c78c02368a1fc61b254dc10d24b09285725f8b320c21a4b08e635c1485725f8878f320b821fc3ff87bf0e7e1be886b14c149b824a18cc21e82a61cc11ca1529430e64bf121990519ff81d3f337e58e95f8f3f177e12f83fa97f4bfe7bfca3f90ff13fe19f024bf030235c92fc0b832521ca4728ad10d62990494319),
  (4086, 0x92152e660c67c762c820c78f1da1f1e35a831e3c6b542d0d0eef062d95fc78f1da1c922d75ee69816a1244a2d8c263098b902a228688318544f302981a27f1a530631cbe7d2c153033e3c63c2a4eec394bc90a942a4981e2935a40c78eec3920fe490a9245c603a2752853fc68185c61137f0a8a60e894a4c3a2bb45a1ac5e92930a8739d4a123174936e68c00d54ff0366167f5b053fc6171720fe203767c683e30b8c21ad9f12983cfad80b8a0f4a4b820b3fb553fc6829fe30b8b8495362453944b5ac526291610d6c53639b1498a60fac617140192e08a7f849284c249422a57e2250a23eb185847d6124a130a849284995fc067c659fc180cf117aa167f1ad84922b30928602e3059fc2cfed6c249159849430b185c50695fc61b25c3ace739c24a195fc1761ce094c2b83d2b852195fc3bd13b0e70a9709250cafe124915b890f2361cef58cee0162dc6c59f1298b60f8c2e30b3e316cc50292e2c1e7cf83d176a2d6b18585ad62f49b341f58c2e287cf907f0a4b814ff5b788922b43eb0922b30b07d6124915985424922b26c10d8318f3e94c19f3e96c20fe2584a894983eb1896c20fe88917183fc0633e65fc19f45da8b1a06171858bd17268185c50695fccbf8525c3ace73ac3bd83fc2491929b0bb049d87c615ce1f7f4ae1290d8319f7f20fe25160ff0e73ac689d8117384af5db84924576128ef60ff0af),
  (4092, 0x5df89ff0cf12fd8a7fe143de8bf851fc06fe0ce87f8413cf3f001cbbf027f847f087e0ffc1bf83393fe04ff08fe10fc1ff837f067e0ae33f81c0b8702e13819efc248c92dcf9c2979250170691481a44e82678e1b8005818580b030b030ad701cac9226c1a46b95fce6384afeb398e04c61017186900e01a63031a7fce71998868d668437a6c0a7fd63330691ae430603455802489a7fce719c80e56491362d95fc226ce63304c6131860589700d31818d3fe738ce14ff9ce338185b0630de9b029ff58ce4963d455b053fe73913f1dc2446909312bfaceb1dc0c6b25826161718490d0d8486322ac0167f185a7fc3912e7227e1c6677201f7e45a89b06bd106b5132bf88887689b1212e2d2bf8cd8e161f859fc69218595fc2730b81831a27f20fe0c689fd2eb20689fc63c7761ca5907683b2453053fe0b8384e0646722612bf95bf31c257f0e6adf98c0d5801967f185a7fc2889738a1fc7937f0a89f8702666772018f1e31649cedb11f492d95fc21f629226c5a57f07b10b71695fc66c66095fc694c1a57f3e41fc4bac81a57f1e31e3bb0a5e25483b418f1d9303c6b083fb5903c776120fe49122e301f0ad1ccd07c2b47330b8d87d630b62c5ffa02e307f9c4302762ffc098ae2d683fc2762d683fce04dcc67700b6c185818544d8bca22657f0a225ce0d61813b1a98971695fce33635600a7f8f62611267c612bf),
  (4096, 0x180c159fc086632278319f125e80acfe0c646dd5c247b788666122578d42bd11419292fc88d0af195044e01944a9e32cc3ac72e0d034324bf0360ce4cc1fe01b069efce99984530a60f88d202dd0863c4689efc66ebe1ce125d8925f8195fc2579d7c252f118598444345bdbc4332835122578d4248a0c9497e44685793950537f0455c22e0c8b8904a4304a4325f8195fc1e3c8be0c61c068b892d2bf84788d5133c09c8130953c2864929b30eb38925f81b41feb199829912744ebe2c032bf9f094bc4616625e1949092283492fc88d09ca829bf83c789b312bf82cc39d2bf9f05befe29ff2a276ea80130a254f18758e5c1a1b0672660ff059850a622429d110baf8221a3d712bf82dd209ce7413088868b7b78726506a14895e35111419292fc88d0af272a09822ae71157018f3b15711ce4e067bf0a19c06e2455ebf1792268fe33e3524089be034b20696c61d2bf82cc4d1fd2094dd8c070b18c8ab68b603bfc6de07f06df8c7be7ebc252ec7f97bf039d3df9c0e9efc163bf863f09f1344b427bf384e14ff9c53fe0b132b408659f82cfc09c9ff117e18fc27d10f17a73074f7e70e9efc162703974f7e70e9efc16270569cfa8119532bf82cfc4ff88bf0c7e13eadf895fc16c778215cf7e243d0aecc701194510e25c0a7fce29ff0589a1ad049b8a67bf05c439c23dcfb627bf598dd0567f0637ea9f82efc4ff867f),
  (4095, 0x74f7e35127bf3a8894f48e048612130686120a9850e9efc3e960ff0e9efc689a24f7e75c1ac1a69efc1ae82820260130926b306c4fe25906c13b0130a4065bc078c60d3df9d31e12462dc583436111843488cf7e20ff09ba8318d13f896508c4c98315c03e0e61cc4331683fd63330686befe1ceb4f7e73d7e239d339502198b41feb1998324e86be257f3e0b3c39d61f9cf5f892226683f87c620ff58cccfbf80ce4365d40ba0328953c435a42430909e233173f9d683fd6333087c6c83e7c1690e7c16e0cc0df09016873a57f05c02dd04af3a4678758bca2ae1c919efc2806e125bd7e14111de8066683f8306512a78921e233173f9d683fd63330a449c06f8480b8e84678758bce55c39d9efce12debf11d12a672eae0328953c1a208d2202a1cc1215321433072e0d10ed07f834ce27f169631e81989696b0a3932698b43c3d7e08cce13df8ce09286496629ff11ab2c0579456c0e03822ab831eadfc3afbf8bca08ab2b83930696929ff01befe0a7fc06e06574afe0f1e3c32fbf8b45657c1e3c60d10cc449c068b80f406d25a57f08f11aa26823841fdaa8ab87057cc380e08aae10f8f0fadd6f20c79d8ab8887c787d6eb1c4a8a7fc06e3505c5a490e6072854c86094864bf10e619906c1e2484c19c9933efe24358c0a0fe0c78c67dfd2eae0f08679f095e74f064917c1e3cfbf83d68acb6be0f18c23435f125e8),
  (4096, 0x3c695fcf8239616758e5d2bf82c0d018ca202d02630692557e74c290d0d3c4912702f8b484568071141fc2102624e0695fcfa5859d61fa57f0581ea05d018f1e25e48c5983112a78c22b3c24597f09257580e86444f7e350e9efc6a12d2b6051542a8488d0f91847c47034afe7c83f834afe7d2eb09efce81be03489db179ca98b3a25612282591d83cf9f108d07f11d12baf1e30210c1cef6d09342325830243086c84924568494f6126ac0c3953c41fe0b308acf1672702783c89efc6a115c544e03a19113dfa0ff1089a1d3df8d849a2e7f4f7e341b03e95ce1456e7f06b1c6a9c0b893df81b06318f3e2257a01cb07f8319f32fe24b20750b7c069106981b0790303c874f7e35cac013b38137222c13c069e7c18165fc5cfe9efc17af1e281204c180b32880b4058263197fac72e0d0d84ef4d89fc421b10a27bf1b0964ec2c9d04c4218490a27bf41fe138193a909d065bc039d695fc6a4709641a87cea27a954dfc06da07906c4a89e3780ca254c47c4660c733df9d30587eb1b27bf4233c49124597f07854c48f88cc63c48e48c5eae0921841593df874f7e35d85a42d2233df80d1374f162486c0c79f7f6b0924467bf13df8d75f01a7bf3b60f2b03c9cac2ce04dca9e2e7f4f7e83fc17c78a04a983289531054c7c4661d63627f12c83612c9d23132501e202630eb41fe0b3069e0d12702f8494065442426218485),
  (4096, 0x2633e21b17ad8242890ad0868927ae19312330966510d65413046b44910d10deb88cc0cfa2e1233096650686541811130a29645aca8360c89e1f189640acfe1f45eb60f3e31e316031b3063c444c5902362e281204c19c902695fc249184b34c2421a24f4f09941e234495fca82b3f806d10ad110d127a7895fc36834afe1b4495fca8260c695fc2bc698b4afe5567f00dc34afe56d14970005a215c215da056851940a110ae5e0ccc248ca14bd1142925f91554e041aed1205035c32ff39d0de19839d3df8d48446832a0a9a02d675315a1159d423c4685672a0a223dbc330b32857a228b4afe2342bc65418137f9455c036738759440d892fc0d8b1817115e4912383807280b43e051675a57f0a85da092b3a468487c0a2dede0f3308ca1257a2247043a943e05197f9d695fc17783cca2cf8d44b3a8495e4912342353f39d4ff82d0f81459d695fc17783cca0d42578d425792448e0a16753fe0bbc4bcca0d44bc6a14bc922478d82d242875ace9efc16887a488687617e710add2bf8927a17783d650e73ace215cf7e124a135087c6a49245a0ff05b3072480b92fc328aa82d673a7bf05a215a0e621a25a493dbc0ef59439d85f9c42b9efc249426c258d80169c4851ede41ae824b8027bf388cf13dfa0ff05be244605f12290195019c902624260d0982c3f58d909e2491c0be2491032a1090284a02e1252224d1cc30),
  (4093, 0x160f22e4491adc4db07004e867136981caca6638f53039288c9d81a19c49833a5a2980d6533c24aecd074338930e4e88546a62be03594cf094bc6d84e86a330e578a3b457c10760ef164b45e75c35c0d62c96e1ac9b4f019245c58d11429125b8b18d84b25a244649170e11448cb83611ad1287f4454c59717c005663c63c35984a380d142bc21c8443418daa554ef020ad086895fc36e3119418f22871911aae0153ccacfe054f1e1123b5084345ae81e6611941e7dfd6a1c6446ac0806b3f83cf8cf8031b3067c018d8b8b8087a03033ea1fc370c3920e4148760c689fc018daa801308661f02f8921a624bc902b3f8484335e4886b2a0db01c8ce4813121993125f817c2521a6244a01acfe01b89d79036886b2a0da830a133e13a1a613834206b3f830a130e50d80356d83e21a6005450e40d67f0f8c018d8b03c39204c2bb3124bf02f84a4362d0240983464cf8c4492806b3f8850fe1b4912bf9570198721ad3a1a60c390ccfa2f502e81210d29784b41e2356c1e30947435f7f0f91d4f019c95310f1199f09486984a5e4aacfe0c67d17ad8242890ad0868927ae3123284932806ec788d53046b421a0deba10ccc2465095e350e03560444c28a5e4ad833efed4f0f8c4bc9559fdad83cf8c78c3660c78c362e301056843449ea2332c4b32850d6541b063c6246513c08c64098925f8133e1290d309224f54b20567f0),
  (4092, 0x3c24aecc394278578d7dfc58c656540e856784af1af84af3a78744688a0fe0f18f3efe1d118d97502e8224af3b61f3efe1f23ac20ea1d29828621d4bb063cf84b3c29125a0fe0c79f7f0972ebc6e07251193a6148a6cc2511ca4872bf88a25674f11488c25a0c6bb2c031e318f1ebe2f3a36833e7c465180a2887623315412c90e512bf8f4a83ccde12d23031e3188c9e7dfc5e48cae347f1872456789ebe2c7951b418f18c7865f115e74f0af3b2b83c6308ce9b95fc50fe54f163caca4a07c252f1afbf87cf913c3e7dfc3e46dd611488c88e4b48a04af3b03cf967f079f0deb60c922f841eb3b215db01f23088c922f831e318f3efe96d707261c9159e124af1af84af3a7852231af831e7c376a0359db0f9f7f0f91d61224bb063cf8f0972d892286d70630a2490e57f0e5674f11488c9d7c1e31a57f1e258f2b2da4c015e76c24af3b4700f3e59fdae9be0c3942784af1af84af3ab3f83c63c8ea60c61450cafe159d1b81124a2598b1a1eb3b031e318f22e0c79f0da0c78c63cf86dc1e31a57f0d936a0318c464f095e35f7f12f248cae0f18f095e35f0ace9e14978d9506318f3e159d3c48ccae0c695fc5bd3c4a1fc6cb01f18c79f0da846b7063cfbfa5713d449094b5b80f4b24f49407a87f5b08a4bc922e0c631e7dfcf83cfbfa5b5c18f3e3cfad4491ae8e018c63c8b831e7c368318c79f0db831a57f0dc04bd),
  (4094, 0x89830e9e1d33efe1f23ac0322681e32260f19f7f0f91d54e0e0487a1890d84af40376090ea40285499167601983d243121b095e806624f7e74153b0127bf3a61931864f3e12328072c093df8c0985098727264c27264f006f8891940394c127bf181311284c27264c3279f112328072c09efc604c497e04c3939326193c486b3b1660927bf3a62433261c9c99309c993c48e4a01be2246500e541e125145766225098727264c27264f0e4a01be0e4ca01ca823e3026226b30e3264c1932789792806f88af280683f83c47c604c35987193263cf88af28072ea05cc1887291cc261c8e5c8342cbe0e5c490a3d4472652df092485499091994b96c121a067cfa53c4b6143c06eb8318c78037c448ce0395121e84a61f4b61253df80dd818c4d9804c3939326193c2739380df0923380e5418894261c9c997c48e4cbe1248cccae03c07090d6302e0f43c4b675c18c63cfa543e86243676191fa41526b0f9f4a61d05ce01eb3ae0c631e8b44359d8486b1166050633e8b71783d675c876121ac605cd4e0e003b0760ec59403838ca01b9be0b3a60a61aced88530d6302a760f0e4664c23327890ca01be2246500d07f078c3278037c448ca01cba983c391997c490be1248549925cb6021ac6054dc19f7f12f380e57078c79f08ce039508952312b80e078c78701c5a1f0cbe123332922e2e0031ace9831993c5e35f0963680c9d),
  (4092, 0x3fd1b735e83efc79f8eff1cfe38fc28fe4dfc93f907f659b7e0eff16fe26fc01f1ffc29afe137f24fe45fc83fb2cd3f1299f405bf9ce3ff05bf89bf0ffe18f03f9ebf05bf89bf0ffe0c7f187ee318fc23f82bb9fe0abf12fe5b65fc23fe46fc8bf8cd7bf0d5f98bf04bf96ccbf157e22fc197e2eea693f81ccd7f19fe32fc63d0bf07df80ffc1df82bf04fe07e61f82afca653f8904f8dfe0f298a7e0abf147e8b61bf832fc55f94c1b9dfe127f247e47fc8df9179a770cbf847fc8df8cd77f08dd67f0955aafe207f3cfe69fcb3f8c7f07df8f3f5594fe19e9bf844fc87f923cfcaad27f0f3f9a7f2cfe3c63f887a2fe28ff059f8a3cc7e8dfceff903f1afe043957e1ffc45ee13d07f09bf927f22fe972cdfaa7e028d23f139fa53f4673380fc0bbd23f121fa23f407e48fc71f8c3a27ec37cfc247e0eff18fef344fc467e7cfc89f8d3a07e233f3e7e1f399d9bc7e123f051d13f207e203f3c7e48fd8679faadd3f091f913f207e3cfc31fab31259b27e243c630bbf94ff7dc10bd9ae7e218c68167ef3317903f1dfe31fc59fbcecd63f0cbf977f2cfe0dfaafe0c3f1da8fe0fbf1e7e5569bf86ffc5e1fe6ff8c3f14fe22e93f83bfc6ff8d7f1a7e33e8bf858fc9df927f227e3ffc117e1bfc1bcd7f045cafcaa9f888fd01f9f3f3c7e74fc664fcb9f83407e7cfcf1f9d3f1993aa7eb52fc0078cfbf87c8eb03c391993),
  (4094, 0x12fae7e0c378fc55ba7e103f1e7e38fc69dc3f307e103f1f7eb35cfc42fe0fff1d7e35f01f9eff5e67fcc5fbed33f1609bf0f7361a47e04dfc97d47109fa03f3c7e74fcc1f973f599ad7e038fc6df8d3f197e18cc3a77e18d33f055a3fe43fc187e2efd4683f8a33ffc7bf830fc5dd8d2bf087f832e83f8fff055cf7f065f8c3f167e2ae77f832fc61f8bbf51e5a47e0d2d36d1bf0684867e1798ed6207f3e7e77fce5faf27febcc66dd13f0a3f93ff277e4dfc97f92bf132d27a07e24314702efc59f8abf147e8b7621a6dc10f9873efc28fe4ffc9df83bfc6df8c7f79a6fe4cfc177e2afc4df88ba5fe229124be93f849fb679f88430f686093f0d7e10f2183bfc6df8b3f79fd9d758fc089f8fbc37cfc207eb378fc207eb374fc207e38fc69cc234492fb27e12bc9fd83f0024e7b39fc6fccd4ff28fe4ffc92ff00630a77f8c7f124b6fd19a3ab49fc122248ade2445ed13f217e40fc79f8eba3fe46eb9f846492f985117a67e03c8de13f3e7e78fce9f9c3f307e5cfc619baf6d5bf0231e8117a45dd02334233457d0847fc8bd211ff22f451e092488ba1243ace5bfd6709f486341f7eb341cfeab1fe80cfa17e41fc806ff4196f3cfc599dfe2cce7f092459a1fe71f841fc8f3f1dfe39fd566df842fc83f8f3f1dfe39fc71f8db9af420fe0c7f1873ffc7df8f3f05bfa8ceff0e20d43b4659b7e107f1ffe3efc79f8eff),
  (3172, 0x81f8f3f1c7e34e9dfbadabf02dfe57fcabd33f257edb66fc0abf94ff28f4efc99f855fca7f947a57e157f29fe51e91f851e8dd93f0b7f95ff03c7e31eeb3355fc05a5a9bf9c26fe5b709bf9cf61dd2bf247e46ea7f80d56abf94fa8f62fc09df937f75adfe13bf26fe4cfc97f92bacfe11bf227e42eaff84efc99f80d2d7afc5a5a9bfac167e28fc49dc3a57f3d7e4dfd65b70774afc91f913f116fa1753fc277e4cfc1d74afc91f91bf1145be66a3d83f0b3f849fdb6aff848fc8df913f0638fc69d0bf61aafe12bf237e1f4861d13f217e183e1a9fe123f237e0d0dba27e1cafd0ba7f5efc069a4fedb57fc247e47fc8dd57f08ff8d51bf016746732fd6d74d17f039c6ae8642c50fe41fdab8a1fc83f8dabbd4188395fc78ee041ba33b8149bfd0ddceb0fc41fb0310660d1ca0cf3efe24377c1e3cfbf8ef554cd4ff089f90bf207e221fd351fc075f8dbf197e2efc55f9cd23f237e44fc81fb4d3ff121993f18eba77e14ff28fe4ffc167ef3fb4cfc2cfe57fc217e40fda6abf82c65fac58cbf3deba6a7f947f27fefb)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 217 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 217 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap3Window

namespace Green14Gap4Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 217 ∧ 217 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(108, false), (109, false), (110, false), (107, true), (111, true)]
private def cut : Cut := (Cut.readDelta 0x23181c53365e39410a3f313a3d144e50462c2e302833350112441540292b262148344b43370d1d132d08031142074a1f 0xe0420220020540420220020140420220020640420220020c60420220020540420220020140420220020640420220020360420220020540420220020140420220020640420220020a6042022002054042022002014042022002064042022002 219 256 [
  (4094, 0x2c287e42fc77f8d3f0ffef3b584e7392bf0b71fc2739f392728f3c273e1d7388a3fa65a1ac8ec247da420618ffae7f55fe81fc5bf919076aec04df87ff79c0fe063f22f5f997f0f926b5efc25abfe42fc49786ceff092497cc5be00f1e3c799b51d8b25d819b07b1bf1e3c7a53f407b078f07bacf078f1db360f1e3c7a53f407ea363b16b584ec078f33608bd8357f637eb7fd33f9eff019d7e063f2278f075f8f1db360e3f17fe96c12729f8f3b7e357f637e99fcf7f8fff019e30fc319e0253d29f8f3b7e3afdd7267876fc78c3f1e3b66c1e630b71fc25fe3dfc5ff96ec18cd5f9f3e33e14d4bd873e7381f19f18976fc3e3126ff897f0e7e13fc15f90dce24978979dfb0635e306cdd8063f22f5f997f0f9f39af7e57fc85f84b3bfc69f83dfc4837cd7f483e339c856167890910e1249218492486124921bc09ce7ce5277df87c67cf8cf82fd27e97fcfbf9c3f2b7e2ffc24902f22fccc2d6b1e1254f0a21d8cbde0d793bf100f6e12497831dcbc56899be0499d02a157a2217ab8d1271a128fa0d024468488d3e177f3e7c1eb15a2f70649235c0f9fa387e9183b93fa145a673105fa10fbc36dcbf40fbf490abc18ff58f11c0c93375efc417e91cbf466fda71689213970fd07cf8d97183f09c3ac7e0c6cb834397e167c9050fcf9f041f0d7bf0c9fad67b56e8157b9ce7096ae18ff257eb5ace6e25e54ee8b3d4ba4f),
  (4093, 0x4e7121afe836f6613939c5e79fcc3f8c6b51138533309c1e47ee34c079e3833cfe32dfe35a9ce34c18ab318d5e7f196ff116a60cf3f987f63360be08b40a8f5117a60337cfd093970fd193f08bf9f3edb50fc5e70fd193f41fa88cdf97bf11cbf466fda62a2387e81e2364fcb9d024ec12486e1843fc5fe05fd09c8fd21ed4d039cf6bdf943f217e34fc594ff1eb5ac265bf88ffcf5f997f2f7e50fc85f8d3f3a1688438e90e729a1f2d9e13922fb553be02f4bfe16dff98c5ea3fd79fff4260c61f19f5378cb6498318c6004f796d0cc28a7daafe0483fc4092bb8925027c2227e8764a604570490f7424851143de02b29424918b02f813e0130a7f40c604f07cf843c0dfd10d0939ce70865101ca6137f1f72037cf7f09241fe07ff8f5253f876304efd6217f3e7e61fcb1f843f1278f05c0f7f429fd2519e62c1dd8b5362d6b59953fc1e7e33b60d3f16fe18fc8d8f067cfaf3e1b3c38feb5aca7f876d63c227e34fc59f893b18598428b9492239ce738726b7517aae112477e09246b54cc3cfe2f5e8bfd78931957f106cc18d79e7f196ff6261d898738d30605b9ad13309214ff25fe87ff8bfa90494b54c17c01e3c78033c783c78f52ad83c7a67d9d8b58d3a3b01e3c78f2b6b078f1e3c52ad92ec5ad6b09392bf63b01e3c795b583c795b583c6bf8f05bf813c1e17e783c7a956c451e276093b117fa47bf6b031f91),
  (2137, 0xc631817d8980318cf3cc60bb79fc6ab318073f1d776f3f8c6312f05f1137be0c6302f8318cf3fb19b3018c605f0631af19e7be0318a3f3e067f087e25f4287f879fd898c3cfe43fc613302f8741be034fc33cd7828ff5e7ffd78979fd36630f3f8d78c26605f5af802efd7778c62f051f85bdebd79fff026317af5e8bfd7a1312f87ce4e5abe0b7f137ef37c0af8727270af87270af87270bcbe1c38cdf072e72c3424acdf0631af18171aa1ca27ce15c3e0f71a7daa3f7c38719a1ce35c3b0d0e7393acdc277e48d7c39389507bf8d7f495c9bd09c9cf85f5f017a8ff5e7fe6306318cd6624c187d098c66b5bfc44dfd02b35fc39f270b0a7f106c0cc3835391151b846329259af4c27)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 217 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 217 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap4Window

namespace Green14Gap5Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 216 ∧ 216 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(107, false), (108, false), (109, false), (110, false), (106, true), (111, true)]
private def cut : Cut := (Cut.readDelta 0x4025315a2059023f522a7a37112924530848715f3b33344e0a2d563a2c54414539383c2f4b43421958352749264c3d51 0xe0320220020140320220020440320220020640320220020860320220020140320220020440320220020640320220020c6032022002014032022002044032022002064032022002076032022002014032022002044032022002064032022002 219 256 [
  (4093, 0x8726b706338fe68fcc68739f3f39c2688c681370e73c7e7ce709a1f3e318c91f8dbb878075b82dc39c2b8739deb873bdbc3af39ce29337c19cff3e7c39cebce21e615c18cf9f3e4ffc2b8003e7a6cf39fe5efc85f8033c78f09257991fee0c633e7cb7f83d898945bc0bff8aef386373af34fe7381460845c849c8a55da09ea4875e169717af30febc16842237390668729a203f3b7e71fccff9d5b45ebc1dfe1bbcb3f80d10c2ae3f9a3f490ad0e05738f6f34fe706537c8a24338fe3481dfe2cfcacd306018d85b8cc0f8d0c29cc3bfe41fc3bf853f6598c726318318c6edb8fe158727029d312d057eac0c1594b4438063428c92720d7f1ae0d060295c8d5088dc9c198bf18dca0f1afe3c7a12601e3c78edcff075f9957fc93f8cefd81facbf101f9dff18d34e93f4b7e7afc31f8ecf067d66783afc1c7e2ffc17fb2cd7f10fe1cfc322ff84b9e2d0c3d4d83af39cebcf87c6342bbe09c857682cfcab9078f397e3c9ff8f1e1b41a84ffc59f9570acc150f02ca2df3067c6318d56e3f851d30ac898594b444c114765605509839ce31bd7826d73f297e39fc96e1f187bb85dfc87ac19bf18cf8bc7663187821fe3efc11df89bf0cfe0ce6673f833e8b34fc47afce3f8d0d0af1819c7f1a12720e3f99ff2c7e4efc898bd170708671fc474d20d3f993f089f8fff11affe55fd6c1cbf2efe4ffc78f17af09f1b920d37a57),
  (1926, 0x633d7e372631b6e15689dc7f10703056e382709d0609c6056cc40c608f985fc1591305644c03167e7c67b41fc053f9f02f7c6319c7f0597fe26fc3bf811fc97e80fceff86b41fc38fe0b2ffc49937e07c67b92fd01f9dff0f683f8d1de17e0a591301ce45644b3029b0a5832888764594b456b6c4b456449219745ce0591bd8b01a29b0ac2dd849760d2632a2d6b2b7dc25927fb08c9ce432e1258300dbf18fe2cfcada146a5ad73858b01a113d852a12b5beec3d7e3317e31b941e3c1bad47f069e1ca66bf835fc57cf161514f02c361c7f317e3558fc9df8f344fd868b2b1e6a59078f4360f177b518212724d6813)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 216 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 216 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap5Window

namespace Green14Gap6Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 216 ∧ 216 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(107, false), (108, false), (109, false), (110, false), (111, false), (106, true), (112, true)]
private def cut : Cut := (Cut.readDelta 0x4871444f3559651c5a3756913b8e165f2e453c43192b5d3d0a516797409a01850d31884b072573221f10471349288204 0xe0320620020c40320620020940320620020240320620021260320620020c40320620020940320620020240320620020560320620020c40320620020940320620020240320620020460320620020c4032062002094032062002024032062002 219 256 [
  (4089, 0x642c9045f8116095e145828b82f153f97bf434de12d2d85e25b62d1380bde39135f818223b5171fa6bf2f7e22fc252d05171f852da9fc5a5b35f8894b41d600cfe12d50b506f11d6151023b21511c90a8892159817ac4b0341e4070395fac0284089c0a9fcbdfb98a063f9190b57f44953c144d7e31fc45f84ff03609331fc45f84ff022c04854590a8b216f096b6005168b40280500a152238080683c824272c494fac0925ff6ae01508546aca4fe2442235ac31ff16d6c24ca12648e120270234223b008b010a842e3fe124854249163ba6e8283e3feb8fd35f88bf16ace091c0a0f2027023b6a4d2613af71fc79b4f3c426dc960dff14f81bfe29f042fcf87c61cf3f18e7c187f2d7e4cfce6aabf3007b4d8f9820ff2df31666f066091fc7a17f3ef310bf9f7f59579891fc7a17f3efe61e96604ed33039edce44c21efa9f66157f3e029b83787cee2f3d92fe3b46fc2377c65d2cc0abcc2b48c1cc3cfeb2af3c62307d330262e62592556784973989792ab3079fff3bfe63fcb7cc262eafcc17a45ce6309ccc3afe3da6655e60977110ce12489dd0bdf977f2e7e5beebf88a275ecddc7f061d3f55b0fe34d83f063c99cc18f7daefe2f5e30eb9f81cb9918de6b7f897a2e7bb3078c8c4b24b9cc622bf71fc27dfc6379b4f303973c237eb330e4b3c251539e11bf3e2cdf16f30e4b338fe0cb3f963f2bfeab315e5a9f),
  (4096, 0x9afc0b8a3fc06a705796e2d27f380039f7e29ee03533f22fe3eee0015d7b5761a7fe47fc1a379ffe2fe8cdd8028dc52e247f3b0dc3913b31bed87f45dfc3b130aad7e1ce6b3f80a384d7ee50e71785a3851fe031ffc5e21a385c7e13f5c1253b82a7a863fea9fdcca7e2e3f54fee40dc4066a7f42a4dc12ffa556b05b8129deaf5e2c168bd2c168a9fd35fb99391fc005d1f42b51f85ebc81394f0751b8acfd460766e04a6e00596002e934cfc117e06c27fe23bf4a092e096088d33f22584b808bf0299f8c7fc45f81889afc45f81818fe04991fc5e26bf18fe868dc39c4bfe95c4d7e31fd0d1bdb81099f8d3c2c4bae09df625504a8fa129c0234cfd650975c20c7f031094e191fc084ed0a315c5e137004699fac4b84cfca12e2284c8fe01391fc2d9d2e028ff4a84cfd09851fe95d702934426191fc5eb01b825409c253c701b8133f226f10991fc089a3f2b807511da3ee1222844ed20bf135f9ee5c37000ba0a4d02c323f89afc0b0b8253e3feb8fc5ea3a9fd35f812a3e8751ca785c099fac4b808d33f425c42647f146e0a3f35f894f0bdb8bc0ea67eb4151f266bf0ae0254131d710c8fe2c06e09548e0370226f48fe96944ecc5dd59e0937090e3c249b6e0d11bf39b89691da703c634b0b48ed34ae780e7c036e63ce7fb2e0671fc5704671fc5760c78ce3f8acccf078c784a9cc287301642e1d82d61518ff88bf),
  (4093, 0x61fcb5f93398729fc0d6f8b382fcf87cf8973fc1bfe30ed3f9f2d7e16bf267e45fd66f81fff9e308df300967b13c1a679583fc065cee3f9a7f05e717a97179d8689e4bfc08edc5df913c7fcf0798d2cf078012db8230b88fc1aa3b7177e03b73da278f4db0fed33c005c47e0713bef0ae0570ad615a2ceef0ceae07286f04c47e1c4efbdad2e02f0ae2c2b8b1dded5c5ed70d13c17fe27fc5e88fca5c7ff0bfe09ff0ffe17e1fcf039c8ac7e7c89f9f1873c058a3f171faa7f71b2e092db147e16d90b88fc171f84e153fa6bf02a12ffa23f3cf44bfe9679ee0054402b6cb8042c2d7f09cb5c297e34fc02cde00352fc54fe0334fc02cada4fe0283bac2b808bf02e82f7e22fc0ca7e82debc0178ffaa7f153e6bf0311f885909cbfe26bf030a9e06e31ff07753fa6bf1680609ae029ba56150ac85bc59216c0a1410cd7e36c85bc5e88fca5f9ee5ff17ad7852e46f3e93c032e190b88fce092d8480abc29c8b49fc13fe09ee0c3f029b85374d7e52fcf645f86fb831aadc1143786623f3800d5e5b49fc3af447e52ee088fce36f58564e79e888dfa4250e9afca5f9ee77b8bd11f9c93f9ef0d13c00edeb5e454fe4ffdcb2e092036bc12828fd22d90b88fc03cf762148bbc007adfb1ff5c7e9afc4bc070c31ff54fe9afc45f8125c05c7ea9fd35f81854fe9afc0c1d6bfaf6b6c066069f998320a121e7de129334fc02cde0),
  (4091, 0x7c2fdf0f84bbe0c69d63f059d27f0ac9bdf0941123ef87c97f9f03df85bf0376bdb45fc082fa0b3a1206cb3d8409fe03e81afc33f8d1703afc73e421cf1df61f1d7e0f245f107f97ff11f7c141f853f03799fd17fa13f347e61fcb5f9cc73f06313ea1f3e58fc9df814e75d039fe5bee3f8c60acc661e83095dc7f18c663e5fcdff0483be1241ae80c8c0c60ff0480bc81923f2b03c63c6dc53a1f3e0f2d9bfe2df057929b84961f1315825fe4afc20f49fc91f958481bfe21fd1761d7f22fedb8ac1a7f3e5afcf9f3596730fc0663e618f9e3064b31a66241e3b1730ebf8f2cfe333113afe525db8fe19ff3e58fc9df8ffb4f29fc04b7e32ef8a0fd2ddadf0f873b382fcf87cf9f3e25cff11569fc18c91f957c2ab5afc186f98bf2c7e4efc0f7e8b7cf84d7b6f88a20f1e7e9bf3c48bf04ab84fc3e6b68fc3e7c0ebf53f5b7e7afc5ff883f08fe1f4efe8efd09c0bb5b0fe1ce835afc0a0ca80bffe738b7a81f87cf91bf09bf80bb5b81c0a81fa93021f80f9c7738871ced33f0f9f2c7e49fcf8bc23df079f9f16fdb45fc20b3d831efe31d7b049f88fa1f0e7e7dea0c631987a0eff1d72fe6ff8249034fc6e453a0f0ef816fe3c7877c1f3e37fc5be07877c0d7f58f0ef818f4d96730fc03ffe7297e7bcafd79fabbf0a5e83f497e14fc0de2ff427e68fc18f21761fcb5f81c6b9ce3b4cfc32fe3cb3f8cd17f109f9a3f),
  (4096, 0x30a4b40c95e31794f0260e78b2c4c78b58e7983371fc5bccc39959e0c60f1a0d0a9cc1a61f3eeb3067e76142ccffa0e0bbf927f1ff70cff8f2df83ffe3d6b2df81e1f7b9fe3cb7f1e3303e4bfc417e73fcbff9f62f8bc92dada3f00dbe7c0e28fc80346f384ffd64697c1e71fc6365be0e4c63c61b6b61fc412ae1c7f1e63ee36e0d6bf00507e92fd09f9a3f5dd8395370ea1d707367603a3f87274070ff0e3980dafe99fc16e6ce043b3a875c16e6cec0b73670ea75a0c5fe0438ac086a6e09afcf9fb8d4d059e7f736745b3ebffe2caceb8001b33feb62e058ae05e93c7fd71f896a7a2a7f3e7854fe7cfea0b33fe63814dfa4ec56a20b15dafe99fdedb0439fe6380c7682aceb80b5ace7f98e028c3fd4ffa67f45fe61f629ff4cfe8be87db76035cac29a2c87f863535bf503f0f96bf3e7c5e7fe8df826fc25dadc002d8ad27f06d846a2c237db60e2ccffad70dc2f3ffe067fd6e3fea9ee127f06d83516f6d1b703cfe61f6b5824ef3ffe716146dcff71a084fcd1faef47f17787fa9ff4cfe8bfc38931b61e87c97f81201569316fc0ddad05de8fec3fd4ffa67f16b0b17f849fd4b0fe2a7f4d7e4ffc81f81f5d70f81ffbb0d63f3e21efe873f8e3a4fe7c161cff21f3782c7bcd9d7ffc22ce79f62b705bf857a07e01bbccffac1b60de5c5e7ffc4ae036f25b1bc33aee103f43cfc639fc451138e7699f809bb8fe30df),
  (4096, 0x3e1b8297e3c9bf9339abff821c7909203df84ff04732f0341b5cfc3dfeb1e3d0687bfc78f41c095d063f207bee2e7e20d2bd67831667fd0678556a5f8c5941a7fe2cadfa75a77e1eff58f1e834df8980d3093f83190d23f2a608a6d27f08691f836e673308bf913f016f68ff153fad495c0445f8851a9fc117e7206d62d6a9fd6a467f0036b14ad85c158b5867f05cbfe292b70591a9fd6103625fc5ad4d8b12fef42e160aed4b801b045f9c8131fc497fdad89afd35b002e725b0b816b2dd8b5897f7b60f658f62fbff7cec6a5f892f06a08ff5a8fe041e8438217e41ee0c6321fda87e03cfc264eff1d749fc91f8c8bf802df3e32fc0bf7c47cc25742fc1e61fc6683f87c96369ff81f1283c64343e37fcf89824af037fcf88ff5a77e003ff02f7d66f87c65df3e1f12e7f9f0e755ad7e17da87e1c6683cc0cffa0df7f078e79e127771fc2873c27fe4efc9bcf1e13bf26fb17ac83ccf1300c3cf2a7812cf01ecb4b3c32fe32d2d8dfff02a4f1e1839e072e9839ff3c120ea1b3c2c4f05ff849fcea49ff0fffaf5e70e7ffd786e91ffc358bf43fc592cf039d3fe177f1aee7ff021b3194dcbfe00ff78e7c7fe15bf20fe0f53a019d7e2cefff9dff2b6760339730d3cc39730782d0bfb913fc17cdff1e22ff41fe43fd36a66124ee866e78b58e79833f33c0e9cc2efe10d07f105f9a7f5d9d7e2ce87cf907985666e62d2317),
  (3005, 0x1639832c730b1f13018d302a78c272a698022fa87a88e8bfd2c2a5f874d7e52ee26bf0813854bf0a5e97153f897fd2d2898c1e41f8ac7300cdf8cf8cc7822fb31e32a60c630cdcd3078c1b56a9cc0a1fb8cf160f39b473078c5e495cc1a61455ccf160d8195cb54e6020ff1e77fcc7f8cc60638953c3bfe67fc9ff95304d98c1e63fdc660f58f4d9e26cc0e738bbf22787b77fc0b6e708edc5df8bc0689e63fc207e223f0da27b16381e30cff8d54e6660c4c257e225afd89a62596bf62781e7f38fe3d9663c03af3f9c7f1ecbb219907a97e03aef9f0f9f08661deff110dc7f1f6f88c1d8bf0823f085fcf5f82d0788fa0eff15fe23fc37cbf9aa3f810ba30e92c5bcc6239cb130e5afd8b1a87e04379fce3f831e32873c627850ec3f871fcf98bf3e05ff067e0beb333064a5f87cfb6d47f0e58a87e1cf8d37980cb3c1ecb633c00dfe0bfc07ec59a4e9e1f3c7e69fd76c6f7f83acf1e3acf0e0bff12eebb3b0e418ffb90ebd53c09de317e4a9e031ff52fc78334dfc)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 216 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 216 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap6Window

namespace Green14Gap7Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 215 ∧ 215 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (105, true), (112, true)]
private def cut : Cut := (Cut.readDelta 0x1a22030830262b412d06133f723854524c1e2f453a092c71573c3b3959533765405a50443e5e56483647424e4a4d4346 0xe032042002054032042002084032042002024032042002096032042002054032042002084032042002024032042002016032042002054032042002084032042002024032042002066032042002054032042002084032042002024032042002 219 256 [
  (4093, 0x6980c8c76630647660c625e878f1e9a9d9830dc26033d9804c19181318318cabc4d01a8c18c64654c18c6c5479824c6f0f9180abe44f064fe78318cbdbc5ebd0f1e1b83e7cf9124c397e5efc0efb491e6815c43c2b97ea5039a7397e5efc0a8a13d7e5efc3d7ea51a84e72fc2257bf14a427afcbdf91050e5f97bf24846ab698bc47b904604f0f8cf98e0b7fa43c2c119165efc9ff917f59d4633858b5ad6b75d927f17a07f337ebc73faf1c6e67ffac5ebd21e3c4987e1c7f33feb5927f1ffeb6de9c25ebd21e0ce078581992c980d81ec6f1215c1cff3938553ff0a7833e7cf9f3e860921205582409e121c9cbf337e5afc81496e02ae4e5f9c96bf21c9cbf25afc89ba98105b9fe124b2dc21f42b0d0633e7c18ae143918c468b5ac7a56825dc3d2f0d7075fccff983f227e3dfc6df9aef11a1cbf347eb2cfeb580abf0f7eb3bcebfaf5ebca68bf8bcfd5ffa8bf447e7bfc75faaec3e7c46ea2d03f9cbf347eb2cfeb01766370e73fce43e7d0a4844fc7bf9d459d4cd19884837092584909b8270920cc2584bac2492424f0edf99bf0ca721f7281816a12dbb7e724e481bc272fccdf939205060e72fce7392040cc1ac2424f1248cc209731bc12d7c1e96f3033e3413ff21fe0b7c4999f459e0c803309ff8c7f0efe13fca66310f43ce9fa01a4592bf7a8704927397e5cc0c6318c78c6123f1d7e4b438249272fcea6583),
  (65, 0x31872493a60c613)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 215 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 215 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap7Window

namespace Green14Gap8Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 215 ∧ 215 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (105, true), (113, true)]
private def cut : Cut := (Cut.readDelta 0x49464d3a5351384e59673e572f60643c40333d2834445b4f3558663b5e2555427245375a5c4a4c5456 0xe0420220020640420220020140420220020340420220020c60420220020640420220020140420220020340420220020860420220020640420220020140420220020340420220020a6042022002064042022002014042022002034042022002 219 256 [
  (2204, 0x16b5a6c33028098c280ddde22859a818d568514045309c1a61249d447dab833938c854193a8e6ec390e73a61d2b87c93a89371799ff5ad665c24a42872738934c06c122610d4248d43e72fcbdf872fd8c5a122607a5925507a449420182298114395447cedfa0289139ce54f0e741a1fff1af3da2f5e80a1475110e69d3f7287d19c4c1844d6311406f1139359881e34fcc724d6c492126ac9889288530f9f467d302da1123e7efcf9558a12450916a280f3f01a8bd444902849214f160b3f5b1250a2f33feb1a945916b0aa23cb953309094a5112a61193f4907cfd193f425f25c2327e9047fd2be43407679d3f1e3ca3f8f11bf8f1e74fc78f28fe250bf07a53344242bbc11be8f86d104a43122c6130450b)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 215 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 215 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap8Window

namespace Green14Gap10Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 214 ∧ 214 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (104, true), (114, true)]
private def cut : Cut := (Cut.readDelta 0x4b4839504e2f416337793f364257653b5556433d4c6453585d28594d5161525b4667735f4945 0xe0420220020c40420220020140420220020340420220020960420220020c40420220020140420220020340420220020860420220020c40420220020140420220020340420220020660420220020c4042022002014042022002034042022002 219 256 [
  (1933, 0x44a78510a84955a23441cff01a0cc9f9d859123424475fcf854026f5103c0a10da14436e0f18d46e2249205c24e2c8b9d9509078185ebd79570c3fa9711f483e82736e0d60c78c78c266309246c2e1593401e3c7b130598318576fc39d1661ce20dd49873a9bc275fd12279410584060e7fa1309206302f6f3f831818249402cd8277fc9286c2968e72a10630fa35ab60c78c31828b180d078c655105b7d68c7fbd4450a2dca0f592423c6a25940614c185b09c8c675a62d24533092892cf0fbfa4d4c3afe9a9e2c92107f1bfe2dfd8a25d40994265086851ce75b6124f923512c8a1449591da1444334ac8a128923492b)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 214 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 214 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap10Window

namespace Green14Gap11Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 213 ∧ 213 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(104, false), (105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (103, true), (114, true)]
private def cut : Cut := (Cut.readDelta 0x7442327a3e291c2c22413765772e60545136584b405562464e4c4d3850445948473c734a455f53 0xe0220320020140220320020640220320020440220320020c60220320020140220320020640220320020440220320020f6022032002014022032002064022032002044022032002086022032002014022032002064022032002044022032002 219 256 [
  (2255, 0x24859c8ec0b530b5ad6e60f9c2c24f60f8f6f4309210ba170316d610d849610d258493d0602c5091a84997c45633418cd16b5a63788690d2ac18244b72e3570e9209a1fff3c7e63fc9df903f51a218d07c93a1907c95e0622e2d6b72c98074da495a8b0da70631a9e55c18caa1dff087fa4d2738170939ca93602c5091a845e315a4cba7e0c7894244b80dff45a721d3f0192e1c93a7e4e84180aba7e0c6839d7a0cd69e1c6b4f01e7b3069f9ccc63ce9f8f1198122b70d6833e7ea52bfe0c78f3a7e23436613927c90a60c79d3f1e3c633a61392107f1e7e637c1a54874513808d424cbe08626d2d2ca05a157f287e7caa0bc4c30b724127407e4f901c124a03f29a2e243486450631875e7259814f3a7e434491d202c4413b)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 213 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 213 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap11Window

namespace Green14Gap13Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 212 ∧ 212 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(103, false), (104, false), (105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (114, false), (102, true), (115, true)]
private def cut : Cut := (Cut.readDelta 0x4f2d764b5452437e0f455d3d3c13293a2f55615165374021313b78504c484a4d5c77474946745356 0xe0220320020140220320020640220320020440220320021460220320020140220320020640220320020440220320020760220320020140220320020640220320020440220320020c6022032002014022032002064022032002044022032002 219 256 [
  (2143, 0xb0b0b11c2ee0923608d840f3ace1a100392ad582449aa20c08616a38271ec60e4ad84566e084a1484aba7e2d6b5b145ad26789245830818d49a115f9eff317e16091b048c1d7f18ae0635e330fe0c635e315919302481ad66063135261dff249c0c1393842b883660b1f9246c1dff249c2441839277fc37048f0613440febc368325fe30f67ff84d1ca24c02d660a9f8d49a08305a4e42c124e4e52c1dff249c0c173f394b0318319ccc6bc630a56b24c0eff9381861ccc127216078c6460eff92703077fc93b03c63081f8dbf7a63069872ac64c20938130938180782d27093a858249c92860196d2703049d80f80df3e1f3e7ca6f9f83bfdeb07e397c38f25a5fe10cf7f0924ed4ec933)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 212 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 212 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap13Window

namespace Green14Gap14Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 212 ∧ 212 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(103, false), (104, false), (105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (114, false), (115, false), (102, true), (116, true)]
private def cut : Cut := (Cut.readDelta 0x5a3b3d65795b59574c533f755e5f5d4f63614749 0xe0320220021240320220021040320220020440320220020c6032022002124032022002104032022002044032022002146032022002124032022002104032022002044032022002066032022002124032022002104032022002044032022002 219 256 [
  (1139, 0x1243683cbdf8b1e74f40f230a41418c09be70919391a60c92723514424461240c176c2406c1b04924e03824939225d44223084b6c2406c2b19983e753092415d4120a831bd41e90570924942890544150924e3128493910544aa80f5e87814488b890f02864fd78140614c4a67c6a1256424a1250781424e4933ca12125646a1592251632650ac91954592495d71)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 212 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 212 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap14Window

namespace Green14Gap15Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 211 ∧ 211 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(102, false), (103, false), (104, false), (105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (114, false), (115, false), (101, true), (116, true)]
private def cut : Cut := (Cut.readDelta 0x8b88413a632b4d5c7e8258b02f29494c534f85768784485aa73255787c617a525e5f647d57544e5b7b5177754b81797f 0x0 219 256 [
  (1454, 0x5a6528d25ea2d5264902c4e852a458b9a84c562a440c058852a45cd16c1c52649177a932941624a35d0d14a9499010ad651a8fa0d240847e3ee02f38e35e9be4b9ea31d82dc999463b08f85937c8ce4c3b0b385b902dc99a4c83e274286aa470c42b4f63493509bd422b0182c4fb799ac086ceb71b1ba127446db1484566981a0d16a9e99636101a0d14310ad3d9cc916ca624b5499bb1182c46b021b31ba2d94c49d118a21ad52652aa59810d856a137a4a4b851ab)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 211 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 211 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap15Window

open Green14KernelCertificate Green14KernelCertificate.HitSearch

namespace Green14Gap9LeftWindow

private theorem widthBounds : 15 ≤ 216 ∧ 216 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (104, true), (113, true)]
private def cut : Cut := (Cut.readDelta 0x7462bcc235a4500e3ebfb37d442926ad20958cb6b01a92564d9e9b052c8f11c8c5473b83a114d42f98d702a7b92332aa 0x0 219 256 [
  (4096, 0x8331a5c22a9f0163223022551902231329d01854c319d05ed816a62a741648e683870c3223022552d09acc6ca39a0c2709d1b18c166182c2fc461b120bea816530bf1186c482fca024b01758980acdd6e683845017c17b63182caa5145529d1b154a749cb0a615a890daa29856a25b61b94e8a6144b6c2d0d2598d55a0d6bdf21ac690b26a53e840c5b318cce8d5aab24848e2c8464471632075721ab5564a9869939030d5aab2446f61955928453422791921031316421372ab12f7861a3a1355b22d8d033942465acbe1355822d9d02356aac91b1c8d89cb3b0b50616320311811b01532d4181147341bdf21a2d9d41ad648b0ef499ec0c5349825a83022ea1996ce6eb36c16e4761df69c8ec3bc1130c88d96ea0cb613350ef0710d1cd0628b6833a73640b49b0d161de1b03118184c426cbe3a7302ca12dd5c926a936d8ec482dcd5dd8e3816d92404d6332596cef2026b199d2596e11ace92cb633d4d0c923196c54175f23196c15761b05d70b990b96b0619246b3a04968385afa30d49ef91ad065b847319812da0c5f8d65b41eb6618e0cb62d98dd635d20c6b59760a1b84c69415861b65a95daa086a0cc6978aad07842ab29f099d91ba4fa6bd7f0c921925662fc38e1b0aa7d56120b0bf13b50bcb7ca9d0e1b8b7ccfcb1cabcbdcc3c9fdfb84b4174574373f7477430268695ce5c9dc58e55eb5ccdc82ea5e13b2f),
  (4090, 0xf9d7388dcb5c6fcc9c97c2cd97d562b9314cf693e5763b191a0315c2628556276d0cb5cf3c0759e21fb13df78e6285eedcc5cbbec0514f82c3be6c71dadaa6351d88633459c70c9dfa18e394fb516d14f9078a98f51d97382484b0e3c585b4534585ab14f8eda81655ecd9738236051169a1f5844efd73889dfcd8e3815143252e7d6d02ae73111630cd88a0f173ea08b9d3638e0a250cd341e0a8bd6af6c44f419cc8f59a890ec3bd13bfb444446683844fa226d877907a4ddf811c37a883da877e2250826a936d8905907d5dd84b5d8cf3b8534b19aec8301acc5b4335d85ab12d76330be8866ca64253bb0d85157a4476841748229815d809ace6835a45a62f5f301cf9c66e81e7be78e72f05c0d3589154a750bd64552bd420a98b491a6b18caa54275eb23181c5848d359901bd8b506d63448aa53d9d7ac80c552bd046c1a636b55a0c632a94c617a08aa5319eed011a4a633dda834b145529d3dbd3159c289f4ea3155c98131de0be5984d88bf8b0263bc17cb309b117e2874b6071129eed02331355ed8b4b604e626038aac6cc4261b97c5b02b5955939616bdcb2432054d4ea18ca82dee1b2c5529d05bda423020276912a72618cb6334181c301a4a54e116a0cc6d6a45b41ad3ac96bd2406cb11c58b5061632044aa5a049729d7a3a4b0308d80513d066b632d41989cd6824b5463024b559cd6caf462b3398202),
  (4094, 0xe5ada7a34e6b362966b06461b9cb9fba0b84569ad070dd1632231aa3359992c85c9155b115e18664b0cda746b4d686ec456a946b5892c565199f9fda13b19c720b804b6025b71bacc769169e20215ac66022a6615cc1c733028b0ae32b259d84e116c35b22f4c8b44d536930d927c8388558c5b69c58cb25a83bca7362a7b930d822981e3b4631964b514c3bc4cda130ca6a5969b3dc986c1459586354a4688c48ae2c9b3d86ce5ad20ba071d8d518f0c1b3d92685ce1836e5aa4e924c4b5cb05ac12936b96322312cb15c5916e5aa4d0bd8d664089158d8c88c490959c7196486cab7b26322b38e05c58f638e2437ca1c302cf6548bd533310b549a984a4ca6223be6c2b1a640623131615ad1a8322f46cb315ad1a8321458945e9c702c9b634215ad1a8354e5368b446446340607dc34bfb095e82e4c17e93d4b49cb04990308c891181e4640ea322302264d4c6a1665991181931965811de322302a65af499b0b63341915a4b64b5e922d92c0c465a748e5c58cb24220b5313c80b53111de266c632d62abd3d621726319522f4442e2c24d66406061c31ac43865349a2c16c9e82ca98d0819667322f48c49c718cb5d00e2b365f39a0d6aa39ad94b365f39a0e130ca6230bf121de08e88e644e815a8325fa28cbef566c56ccbef58ba65f7ab324f1045b02b373418e5aa4d57a728b4db594c676d394da34c3753e3f7417),
  (4095, 0x1ed08981654f6471174c259ac6621bcd7617adc65b0cc2e9c27006446a5a2ceb68f1a66347b2fe980cd64b758a01806352dd62a874ceb68f1a67e7f656116398af3031cf3bfd81322d40ce5084d56d5904d09134e426ab220be462a7b5d95998b7ec47110ca6f30abb2b0d252a3b5dd5909592951daeed130ed09522bb33e318a2b42a7bab420be4415e6bbe5ccbb2185133cc2958e593923018accfac728417da999082f8aaecf7cb99a82f8a9ef9b45aeb1a7319aa3223bb3da1130d52235185461b8031599806a3158d02f91238b31199cc568671a2d9dc66a64294a917be6518ac26c4e5cc5d305603323548584031aa4467609b96a8417d88ae504dcb5420bec456a9cb500cca90b0b1f4031a2b52230a8a58131592c6676098ad8986530df2abbb28c68a6ca915926c3521de0be07087363768b21868acca91180d2c646a8c07e729c8e633ab1952038588ca901ebe946a4462b01a2b7660aa53d8eecc2f8d3a3358fb1576e686e32354854b191a6b5199c2212a0b1daecf70dc646a90a963203527d8ae601991aa33312d76d7c854f63b86e01991a6b330d32a42a59a686e6b19d1ea2dfb34e8c654666758cdf6e619b8c2b5d5803fb1990a52a0b1da589615ac85282caaec77c642bb4a0b1dad886e37985eb2b06a90b0dc646a90a963234cc5b75958eb2db22b01a90ae61996dd7468c1851b16b32fbd1ab362b673),
  (4094, 0x53478da511e611d1601991a240a18066b3224681c329806365991698d3a04553ea58d300da6ceff601f596c0b980bcdac01fdb8cd67190facb604acf35d90c43527b0d8215d1acc80c6a9030dc05a686e74fb7596dc686e89c60a7b05e6d602574601886533d86d16c886c32986cf608d519acfb3e72b330ac29ac1516436194c36c8d05054a5c18cbef46a0dac12054e5f0153e8d01526b837444d1ee82a2cabcf4c542b5976c35214f60d18cbef46a8dacbb61a945ad976c352518a7b04cbef46ba5db0d49ed17065db0cf68b0aa5186e3cc238c9ac6a8eed8632246a19ed166610d86a42a221b0d485f4640a90b6621b0d485344361a90b06965db0c867b0aa5cc56c70801827c642e7d3304da8a8edef2c509a1924f52951df233bca718d5476267a7ae31acef29c63551deb6865488c2fa32a4461651952230bc632a44617478c88c2e77018d447321131952234445aa17227d3d4a0b23890a505bd356d2c398462612231b89ad1c58e6524a7b1d91899295059ec8e2866a39bd84731af7908c6a8d108d466b130d11a8eaccc7a731b0806a494764626118d440be85482c4f25a131ba92950591c52c1a6b118951999a3cb6352ca3118aa57a4c58d62352344f19466b3909aac8c4e77531c91732911898231308c6a211891bca5846665591118426d68fcc5acbeab6b3d357368d229672848b9956d48b911868c45295),
  (4096, 0x6190ca69b0aa76d14b043799dbd8c35253219d8090c666371e592658a98d29ecea1c98e353798f644aa53a0b1d823da5223b3a862a94e91058ed2c54882cf63b331b08954a74163b0454ea5220b1da598dc63a632a3b05f9cd8d1eeb41ba632a02d3319add675ed291058abb2b1de00991a1c98c69018884d89188b2fb15592376c33099d519d8e6a33a13622817f66ab22cbe1302caa53a471cb0882ce954a3b13633609b12912146ba33317b47ae982d14369b6db24894c617c1b0a2fecc1180cec5b19859534ce3677b5665b1b29d1304c69c6031acee63b5e929531bdb3d44af4eea2dacc6c28b6639b1d4af76f10ca90188c48ddb1d94990188c48d1b0a12366d14b08642e3de60f09cedc21c9b512ce8d9a603259d144b3a5b9b34c665bcbfb2b0552d985f036cb0b662fc5bf6a33a333eceb9d590dce8cd464bd401fd98c664b7196ce95996bb1d86c28e6a39b460e2c3d68f1ab33cd1614a68d18433da2c0c449519991602250c2b9948a746044ca4f614a6d6023f984a91b1622731a284888a350c1486a4f60bba605458cde669a1886c3521b299ec283f672e7dbc74272b02886c30d8199520a0d9803677d305b32d806652b3b96c17312b47b3b96c12ccb6c80d4898d00dc6b300ccacd2b478234b6563cc238499018ac6c582fc16543bd16250c24060456370c24c8ac08d53190189022b1a3601a571b478d677),
  (4086, 0x193897dc90f93f98fac75de23bb0f0b1dfb9cba1ba13bff21b9e3a13a03bedcf98a039ffa079e3a8ddb860e7bf15cfdcebc89ef1df3834e4cf1dce7cffd29d23cf9c60eedd9f8e7cb5d963f755e2f73e778e49f4ffa385e29bad5be8de07baeb8af8e389bf704cc7d0fcffccffec7eefb46f28f26797e3f74b1fb9e3e305c519bf1e720f2ad47d5783bd13cefc95c83ca7f2ce7c5be61e97e23abf03925b78639244b884f6d268631158e637924b309b1db36c17a8230189b115c9cd80371acd53572c45729d0ac2c6c0da6dcb5542b72760db6d36119ac4f2d6506daa6dc85a9a585f09b0d8efcc05912a94e8d8a62527363b02f524da86c4e5823a3d954a741154ba66b1425267b6a158c1d9a663cb2404c6d31404b6363d9531a5934306ccb2526d42f1958098ad8919b154a45e8ef953056640bc48cd85644ecc569cc6917bc9221826c457362a95e9d05f32619256613153a94ad8877c911b04c5529d7bc8a9d4a562a75ee24450c92b309b123b61d98ca968ad06b394ebd0ad06f42f54ba405f82fd9825b666218575104b584bb97c29bcc0cdb6c55282c51326c7b2a74882cc628282a194c0ede3a6068db0dca54c76b2481b49856d8bf06d36db0bf660ecaa53a0b1b154a74760b9b154a7416289b29a90dca776c4c4a7416364a7417362a741628c6749b2194d486e5dbc41d9212046cd84990188c08d5236141b),
  (2337, 0xffd0f8fff91ffa1fb14be43f628be9fc5ae78e66ee7cefd5788658e55e25f52e5ee21f25f6a4fea9d87866eb1c22daa4dd0b1269b0b6936930aea99692684769b0a08efdd24b40aace8dae7157b0719baf732719b93b923983b0f14b9cfad753e10cb9cc1cb5dcf905d638a5c99c9fcb1de78b1ddb88658ef9c432a764e0ed0ca9ca7cb1ca5d87b1f0e5d238e5cf1d2f886cb1db1f2eca5c81e7be761d927a475ae29725f60e39731f3073f73df2d70ede3a8f21398797390dd4b9ffa27aa75be1fbaa73af147953bc716f987897ca3d63b9707641e51edb432c763e2972196f94f957947b07109ce7913eeca5cebc91cb9d6bb3f17b996c3c79e5ee9fcbb21f2471d987adf18797b9e796f9dba673925f3145f4fe53e5be77eabc76e5ee5aef31ffb97)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 216 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 216 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap9LeftWindow

open Green14KernelCertificate Green14KernelCertificate.HitSearch

namespace Green14Gap9RightWindow

private theorem widthBounds : 15 ≤ 217 ∧ 217 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (114, false), (115, false), (107, true), (116, true)]
private def cut : Cut := (Cut.readDelta 0xe0265c577082011a7b6533880b04717b38fc2bc41239e9559b9984a291da42c502f9235a13e86adc832149bd726aa05 0x0 219 256 [
  (4089, 0x93220b0cd0c0b5a332263735306719c519998dcd66930cc69d2d990308a674b672db5184cd02330b18c34085a4ca3330d3a640c28788348813a6519c4de61a4409d467243489d467a36d808d2274ca3385f0d320489d467e60e90a32b67e659fd8c546030db58d7036e46b80cc406e4365bcb7d834b6530b42b35b47a835c0623461a07ecaca26ac02ced59209826f36d82fc1d20905f6d95c30d3a46ac2556db05f2b060274895130304c333dad49a135e18f6b526450c1b2099579b6c0b3a4869d0246ac7b4982cd617c6c3dacc560b42059ed0a19a05aa7488890c1212243679008d3a642f866058ccd3a420b06ac26210590cd0277902c9c55b88c77de842b4e644867b248569cc867b224642b4e644867b64e41b0be25e61a337bb74b187b42bfe33247b42bfe33231ed0aff8cd92b066048c23640bef3a64c39a12243247b5a5ae684890d26c9c82f8979b6e97405f72ab930d3205ece33d8cd7fcc68889ca8c4b1a4c66e61a333206102fb95189439455fd888cc0918486dca0fcc24b729c82f8979b6e9b3167e672c34194c8cb509098d6b9a4cf62b64e4c506e4a61b0be41f9b6e921598c6e6933dca0cdcd6a1013253933d8ac6bb5a27079b909b2723be255bb5f53bc93cbdcafecb864addafa9de57e49e5ee42f57d2dc1df51920d77a1a5ba3125750efb962adc2d11cee278a5cbdcd5cb1cb7cc3cc9e07b47),
  (4094, 0x1a14ae586853a2605921a740e2c7b224315a4c3408cc2c28d86609890d8a0980c486dd2a7d84ca890186c100c495098164ef8031df0d9999dd269553201991df0d82458ef88c3628068b323be1b770c330ac166b340b44c30d84c486bb4d9628d6959dc56930a0b044315ba35b3b8ad2614430a2b759c46773a6b4af66773a95133b9d35a5846b1995a4c748b01b111a934235208cc8858462c1c4f56e24f2ef33f1d7277077c95666ba304c8cb6037a64ecbbcffc1f5ce1779a7c3f3df6d87661e5de55effc9509d11d05de78cfdd78620d73be8b521626292d1d86fd0ec3677c3b1df2b75388580332add4913bd2ff8490f54829ebc5a186c0a055ba94597fe2160db1b30c9d0a89cadc640d2f4654913b15fe8b87902429ebaff1df053d78b053b0d2ffa42c5fe3be8b2275279854a776639620bebfd16198544e1997fd308e610994e25d9ddffa3148928cabd14f5c2c14499747aea44990b0889c06a32aa44d99265224cc22b05a33a50b7fd6c21ad1996ccef8859696d8d98865b5ac5d04cb63205e85e58a0e11cc2422b05855b2115e37fc13219cc215a4c16856c5b298efdba3c8e0f8b5ccdcc1cbbcd3e1786580c0b5b4657508d180caca24cad83208ca8c2fb2c480d6c340913a64b68ce260d3a048a33921351868132748a33f9b6cb60be361ed090d660b34c9d02cea531a4d6688109798105f0dada33f25ab3),
  (4095, 0x137a3d6896d52ade31326c96d528af1bb3d3ed86836584d920c26d36580df669a60311a932fb04652ba32a36988d962a18435be9aa511ad8b63b2186dd66806fb61a0d961364652ba61a0c26cb38f4c57b6b186830ad6aa15a6c4ca64644f5a432ed13d69ce6e9177367344f21ad00cab0ca68302132b64a4372de9865341816584d92a2a34c94c081a5804a6f48c2b39d98a8d02537a961a04a6d62af6933f620ca6132312d37966194d06059613644b15a6d52d2580a1fa2c98cb32d06530dd195018f6bb3982c87a728c74d8644f624302eb61c18e6a94c8c1b22790d8818322790d506c0bac0c735aa7487b49c4f1d3598d269bb474d66349a18ac74c6934db3bb9b22180ad73159202f6d69a6cb13366988cac865188cab4e51912a32ad389e2928c6936772335acc2b31acd2b3b9244f21817586e91cc56cfd805d7b67be966677c85e7febfc2ee5219090d8b98bb5ff39e2e30d90c8b730a585fee50d8a10da21cc8affe2430da12b5b0bc0a01b911c32804cc03330976369619806e6104d0f186c2c20ccc114dca0e10da2077ccc10cf0c1a44a8133c94d86ab41c2e632c480e2c8b1312cc61a44085a4cd614ef20980c4953be1b15320429d19e1a1865480c4c14e95020ab349a20a74d64b6790d8ca986654094cc9df39018ef991186f0c2406a6aeddb00b243489d0306b80e9ab0eb21a1409923521a6409d0313),
  (4091, 0x30d06c4a70a4c74c6936774da216278b6c31d94ed310d96c76c34194cac1b1d3598c56933b61a0d8a192ccd900a236aa652a9481846d5664dd3f624d4e98c2a6d9b432242959f6832a5301ea1a04a6542ca32d44da760512a66c2429582895368a63429502f7514c695021651b028932034cd82958c906030d9a14a81d464e812b6f58736a978c9b15868502f750d2a042ca360953362b6bd64d8ace6d7478c61336b3012999d42da261912231912d3118a56322446a5cc14ca911899b0d0a54a611a904cea299508c4a9042cb8dd865f7180ea768fd4cbee301d4f28c8974cbe75a3caeec2b6a7474acaf600ddea74576834a81d54869502f4e9189013b299630d335e81230d02f750d02f690d024858644a8cab4dd1a0224ab4d97c67b19518969b2f5382663f55f4b740f55a6cbd1e69b2d8c5430bb5ff9b75e81e3d8363b62ebbb219a9cc67bb5c6bfe62e6f7c65f0a63432ffacda9cc76997c86b404a776365db2faff90ce78997ccbe63435ff190a54d306ecbfeb32ffacc2ea731dbd7b696347836c5d797f6c2316f57d8094cb696a4c85b40d8ec26eb625b4b0681630d025bb30d02f52c340bd2d85ea0214b76f189b4a282c2332fb0a561db1d45b34c0676eb629611b57d92d4990b6dff0cbed4da32fb2b058c816635ff15ad04b653d4d3118b13cb44b6a9568acec4b6afb4aa428d8c8d0a04ef58340853a36eb),
  (4092, 0x8bbb0342950397f6c6770b0d6a7677156672c516ab63445b39559a15e953955a2f6010a57914c295ab2dbdb48b2da97ac556660ec0d4bd2979896580da65710a63488119fdbcc495019b797568bbb71a58359d819aa50d227490b466a4b0a24d7e80b3d98f532fb8cf6634b1194cb0d72ad31435e813a15accbee33d98c29d27900b3598cd2a048ea65f719acc6334b1d024653ccab2c35da6a3144b05a515853a4e21766950247532fb8cd67b318cd2c5596d314fb7980d9656512c169429d262c3335f40b359a04e91a50c5986bd29816bfb169115d998aacb6f5ac6b88b72abfb22cb6c557e6f4a9165b1db155819cb155a2f2d2c4b44f5a453643a4628b55f99cb145aad52ac6b9cb145bd55e58b26360e9acc61d94c262da36cf7cebd03f10d84e6c1b1d95b504d8b99d64d9d0a2b31e21b353a1456633b311da0ca70a3762d0d9a9cd6bfe7b677eb2eced0ed9e79d79b681ef7d2c32fb47dd9ecc426e612b2138d0b53b47dd9ef531997dc684f6634b32f8768309b9343b4184dcf19ecc610ed868309b9d4ed1e63141576633d9139630ad74c4363b61a0c26e5ad0c42eb73197f6dc61ddff3ac365b1dbd9cd0a59d65b0d8ed0a289e2d8ecdb40fc3099b681ea6e6d215da279136d7fcf6e344f15690badcc7b5ae34297362b310d8ed868309b943930e98d26ceee644148aece6866c3a634db3bb98b61b61a0dec5b),
  (4093, 0x4b4a24d668c6cbe93719ad0824791aa5259ac0c94d7460d23461a0488195a4542334091e42b3182c969498b1c88d16a413911a9093588e2c24d7466948911fa72a4465316a89a1fd8728b7bd602c375999ca2dea955c214c681a4bb39aa42bb33ba4c66e7e642bb39e986812a07888b52e44cf36980f13962a61e30bb718ceac914c68103176e319f980da788685e4ed2c157a6a4b0a97ccd496174c34afdc58a8d0214e918985466342913b1631853a948de9209359d86813a44a919a894a4b0d0274895238b0301674921d4348814b12d09194f48c35e813ad617902aa6a4b4a17ccd496942e99aa52581829ac6b8a8d0214e9123c4d5285359282c5614e93462a337a059acd02d266b04e91a50e0c3d532acb4e647d24065a13255a76868cd48a58b06b88a6c96a220428ccacb8dd8f54c098efd2d1982bd2276e3ab24ab0d02532276065b3ad08a8503682bd22765be45b19a1718096fae2c5d9cd0b2faff91dbc52c30d063b09fa4876061987613419a4a25130c2683168cd40b31922a348814b4a1a05ac2f20d0244aea3182c90d220466552c04895942e26a2a348817a960592c90a962d0f2c1a9d818561215668ad6a968c9b6a95691a4456a6fd029582a9133629852a075351215114ca910214672e20535ace6c242959105358959da298d0a440bdd4531a44a810b2d593612560a34a81d4144acd1112a0428ce5),
  (3522, 0x20ba3711905d15d2a772545747752e2ef3df34f76e7aeb1c3b2df2c713baaf30f13b90b91ba929757ec9c34f5be00665161b45502c889816847ae8ae89205a15991e57f8b1c99d8f8d3cc7d8799f8d3c97ca3d938abcedd77ab70765fe63e5deedc85eb7c55e4fe52ef9c55effc5bef3c7a76cfc56e2373b2df2af64ecdc3af4be3af3df4ee3af40f3f73df54e1daade957b3710fcf390fd05d19d6cabc84e7efe9e933a5f5de2af2772a763e43f3272ff417467227aaf57ebdc40f57e78e2a72bf7be2df7599399f97bbaf1e9139d96fb3710fcf396cf1cabc97cbfd778b1c9dcc9c99c55e78ea9d8fb5716f98795656ec9c7ce61ea5c5b23725f7a64ebdc232772972b72f73d758e30f6a8be84e45e417ab4fe3cf30f2ef75905dd7b3f60e247b272279efa1fa0fb6ddb8bdcb1cb7cedcc9ca5cabcc3dff909d292bdf25ba2b99b9dbcdbcf1879639939db9aa6ba55ef0bc94e7fe91e40f85e79ed5c64e7fe3df4daf72df177b0f3cf25ba558e3df76f11c3fe44e58eab3b72778be3cf3ff12ce694f03c58e5de9b75e39a53a2ba6cede27a1f903e17c175ae006b80cad3d617c11bd2406a3c31a92cd6061192126ba33b096944aa5223)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.BatchCertificates 217 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change batchedSearch _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 217 units0 :=
  Cut.batchCertificates_sound widthBounds checkedCut

end Green14Gap9RightWindow

namespace Green14Gap12WindowFastPlan

open Green14KernelCertificate Green14KernelCertificate.HitSearch

private theorem widthBounds : 15 ≤ 213 ∧ 213 ≤ 218 := by decide
private def units0 : List (Nat × Bool) := [(104, false), (105, false), (106, false), (107, false), (108, false), (109, false), (110, false), (111, false), (112, false), (113, false), (114, false), (103, true), (115, true)]
private def cut : Cut := (Cut.readDelta 0x7556323a7677535a593e7b255c13384c33017a631f0a445d464762515e505457606616524e4b5f4d401c48423964744a 0xe0420220020140420220020640420220020340420220020e6042022002014042022002064042022002034042022002086042022002014042022002064042022002034042022002096042022002014042022002064042022002034042022002 219 256 [
  (4096, 0x7316fc1fde3f31febc018f6ac9f8f1e03dab27e3d26a71139fc01ed593f1e02593c07b564fc127a4d4d246f0248f5927e076fcc9f8bbf0e7196d9500703f31fc3a3b98f065bd593f048fe85fc1bf9cc93c065b91fc196d93f04b2780c7f18f6ac9f824f49a9a4b1df603c799492137f21fe36f226d40e3d6a080c8488c7afc1e71a9c51207bf9ee3e1ee07bfa2f8d0e3387182cd4de1f0f3f9f14f83a7e4cfc8ff917d08ebf9f3e8f907c2d61f2af84d40fa2323b7e043859bf628331fe30a257b9710530eb4caa00ee41610b5a7707c8c07c35df41f35f1bb7e1f486c157f3e90d62fc4493a7e2bc5042c7f8b204ce1e3f287e7cf8a3984dfd21a621546d039c475c67028719c0bb7e1c0a197f08d06e3c0a0560fa3b075e3f327e22db0b4197ff19c0a1ce719c0a106338ceff997a11ff1efe38fcf6edf886a0d42496da1dbf15fb368248492230352d77834cc1b4e1447afdca0cc7f8c29053c655065ffc78c66803c78f0e747cf06fcf078bb9e0f1ea36516a1ce765c1c077a2f5088d72f2506d0f1f92117f1a9093c7e77a37868083af9f0d0f7f8319c6ab706338cf7f98dc5d81de077fd2a8873bfe950fa455c24e031509087facd0ea60109f9ebf1a77c71f9f10743fd66af0e17942438d4a885421d2a1d88319c6abbc270a90fa1ef2b4078f146ca882374fc90a274fc4fa83ee0e739557889385504a2bdca1b9bf3),
  (1807, 0x116b628b5ad61256c2685ffc3a7e94c61d3f2ffe3420b80c08a0682c268b5ad6b60e1f02bbf84323438c60ee13080c2d08492d0a24bb087d01f8943afe331c43f7e83419e3f198c5b03afee42ec474fcc9f87242be2442c1a15ad6c44d0588cc596261f5958eb235ffc090fc52244c3b7e8c5fa3e3b701b605b584cc5ad6b0e9f9cbff8f0361333402050d045567f0e9f8f5d98130632ffe1d3f18d2b8cec1e3164b3d4d874fd183f05d822dce70eb87d1f095e44be20bf8b311d3f4f4c289d33b01e3c79948739d9690877874fd2a45760064fca5f8bbf0e7e53bd7a37f17af46f)
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkedCut : cut.Certificates 213 219 units0 := by
  repeat' apply And.intro
  all_goals first | (change search _ _ _ = true; decide +kernel) | decide +kernel

theorem blockCertificate : Certified 213 units0 :=
  Cut.certificates_sound widthBounds checkedCut

end Green14Gap12WindowFastPlan

namespace Green14KernelCertificate

private theorem ordinaryWindow {gap : Nat} (pos : 0 < gap) (bound : gap ≤ 15)
    (notNine : gap ≠ 9) :
    HitSearch.Certified (windowSize gap) (gapUnits (nearEdge gap) (nearEdge gap + gap)) := by
  rcases (show gap = 1 ∨ gap = 2 ∨ gap = 3 ∨ gap = 4 ∨ gap = 5 ∨ gap = 6 ∨ gap = 7 ∨ gap = 8 ∨ gap = 10 ∨ gap = 11 ∨ gap = 12 ∨ gap = 13 ∨ gap = 14 ∨ gap = 15 from by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Green14Gap1Window.blockCertificate
  · exact Green14Gap2Window.blockCertificate
  · exact Green14Gap3Window.blockCertificate
  · exact Green14Gap4Window.blockCertificate
  · exact Green14Gap5Window.blockCertificate
  · exact Green14Gap6Window.blockCertificate
  · exact Green14Gap7Window.blockCertificate
  · exact Green14Gap8Window.blockCertificate
  · exact Green14Gap10Window.blockCertificate
  · exact Green14Gap11Window.blockCertificate
  · exact Green14Gap12WindowFastPlan.blockCertificate
  · exact Green14Gap13Window.blockCertificate
  · exact Green14Gap14Window.blockCertificate
  · exact Green14Gap15Window.blockCertificate

private theorem translateNine {c : Nat → Bool} {p q base width : Nat}
    (h : CentralGap c p q) (gap : q = p + 9) (start : base ≤ p)
    (space : p - base + width ≤ 218) (bound : base + 9 < width)
    (cert : HitSearch.Certified width (gapUnits base (base + 9))) :
    HasProgression 218 15 c := by
  have left : p - base + base = p := by omega
  have right : p - base + (base + 9) = q := by omega
  apply shiftProgression space
  apply cert _ (gapUnitsHold (by omega) bound ?_ ?_ ?_)
  · simpa only [left] using h.redLeft
  · simpa only [right] using h.redRight
  · intro i hi hi'
    exact h.blueBetween (p - base + i) (by omega) (by omega)

theorem progression218 (c : Nat → Bool) : HasProgression 218 15 c := by
  apply progress_of_centralGaps _ c
  intro board p q _ hp orient upper h
  by_cases nine : q = p + 9
  · by_cases leftHalf : p ≤ 106
    · exact translateNine (base := 104) (width := 216) h nine (by omega) (by omega)
        (by decide) Green14Gap9LeftWindow.blockCertificate
    · exact translateNine (base := 107) (width := 217) h nine (by omega) (by omega)
        (by decide) Green14Gap9RightWindow.blockCertificate
  · have right := h.right
    let gap := q - p
    have q_eq : q = p + gap := by dsimp [gap]; omega
    have pos : 0 < gap := by dsimp [gap]; omega
    have bound : gap ≤ 15 := by dsimp [gap]; omega
    have notNine : gap ≠ 9 := by omega
    exact sharedGap hp orient q_eq pos bound h (ordinaryWindow pos bound notNine)

end Green14KernelCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R2.H2 := by
  intro c _
  obtain ⟨color, a, d, hd, hw, hmono⟩ := Green14KernelCertificate.progression218 c
  refine ⟨color, a, d, hd, hw, ?_⟩
  intro t ht
  apply hmono t
  cases color <;> simp at ht ⊢ <;> omega
