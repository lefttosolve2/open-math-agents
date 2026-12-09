import Mathlib
/-!
# A certified lower bound for consecutive cubefull integers

Every positive cubefull integer is a cube times a fourth power times a fifth
power. An even cubefull integer is a multiple of eight. A bit table labels
its quotient by eight oppositely from the quotients required by either odd
neighbor. The kernel checks the labels on all generating products in range.
-/

namespace CubeCheck
open Finset

/-- Every prime factor occurs to at least the third power. This specializes
the formal-conjectures definition of Nat.Full at three. -/
def Cubefull (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^3 ∣ n

private def scan (fits pred : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => !fits lo || pred lo
  | k+1, lo =>
    !fits lo || (scan fits pred k lo && scan fits pred k (lo+2^k))

private theorem scan_spec {fits pred : ℕ → Bool} {depth lo i : ℕ}
    (ok : scan fits pred depth lo = true)
    (hlo : lo ≤ i) (hhi : i < lo + 2^depth)
    (mon : ∀ j ≤ i, fits j = true) : pred i = true := by
  induction depth generalizing lo with
  | zero =>
    have : lo = i := by simp at hhi; omega
    subst lo
    simpa [scan,mon i (le_refl _)] using ok
  | succ k ih =>
    simp only [scan,mon lo hlo,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    rw [pow_succ] at hhi
    by_cases hi : i < lo + 2^k
    · exact ih ok.1 hlo hi
    · exact ih ok.2 (by omega) (by omega)

private def limit : ℕ := 1000000000001

private def mark (tag : ℕ → Bool) (x : ℕ) : Bool :=
  if x%2 = 0 then (x%8 == 0) && tag (x/8)
  else if x%8 = 1 then !tag (x/8)
  else if x%8 = 7 then !tag (x/8+1)
  else true

private def checkC (tag : ℕ → Bool) (c : ℕ) : Bool :=
  scan (fun b => decide (b^4*c^5 ≤ limit)) (fun b =>
    let scale := b^4*c^5
    scan (fun a => decide (a^3*scale ≤ limit)) (fun a => mark tag (a^3*scale)) 14 1) 10 1

private theorem from_checks (tag : ℕ → Bool) (checks : ∀ c, 0 < c → c ≤ 251 → checkC tag c = true)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^3*(b^4*c^5) ≤ limit) :
    mark tag (a^3*(b^4*c^5)) = true := by
  have A : 1 ≤ a^3 := Nat.one_le_pow _ _ ha
  have B : 1 ≤ b^4 := Nat.one_le_pow _ _ hb
  have C : 1 ≤ c^5 := Nat.one_le_pow _ _ hc
  have hbc : b^4*c^5 ≤ limit := le_trans (Nat.le_mul_of_pos_left _ A) h
  have cb : c ≤ 251 := by
    by_contra! H
    have h' := Nat.pow_le_pow_left (show 252 ≤ c by omega) 5
    have h'' := Nat.le_mul_of_pos_left (c^5) B
    norm_num [limit] at h' hbc ⊢
    omega
  have bb : b < 1+2^10 := by
    by_contra! H
    have h' := Nat.pow_le_pow_left H 4
    have h'' := Nat.le_mul_of_pos_right (b^4) C
    norm_num [limit] at h' hbc ⊢
    omega
  have ab : a < 1+2^14 := by
    by_contra! H
    have h' := Nat.pow_le_pow_left H 3
    have h'' := Nat.le_mul_of_pos_right (a^3) (Nat.mul_pos B C)
    norm_num [limit] at h' h ⊢
    omega
  have row := scan_spec (i := b) (checks c hc cb) hb bb (fun j hj => decide_eq_true
    ((Nat.mul_le_mul_right (c^5) (Nat.pow_le_pow_left hj 4)).trans hbc))
  exact scan_spec (i := a) (pred := fun v => mark tag (v^3*(b^4*c^5))) row ha ab (fun j hj => decide_eq_true
    ((Nat.mul_le_mul_right (b^4*c^5) (Nat.pow_le_pow_left hj 3)).trans h))

private theorem incompatible (tag : ℕ → Bool) (n : ℕ)
    (h : mark tag n = true) (h' : mark tag (n+1) = true) : False := by
  by_cases e : n%2 = 0
  · obtain ⟨h₈,yes⟩ : n%8 = 0 ∧ tag (n/8) = true := by simpa [mark,e] using h
    have e' : (n+1)%2 ≠ 0 := by omega
    have h₁ : (n+1)%8 = 1 := by omega
    simp [mark,e',h₁,show (n+1)/8 = n/8 by omega,yes] at h'
  · have e' : (n+1)%2 = 0 := by omega
    obtain ⟨h₈,yes⟩ : (n+1)%8 = 0 ∧ tag ((n+1)/8) = true := by simpa [mark,e'] using h'
    have h₇ : n%8 = 7 := by omega
    have eq : n/8+1 = (n+1)/8 := by omega
    simp [mark,e,h₇,eq,yes] at h
/-- Three bit tables solve the 34,992 label constraints. Each input selects
one bit per table and takes their exclusive-or. Only the exact labels checked
by the nine blocks below enter the proof. -/
private def color (x : ℕ) : Bool :=
  let b0 := Nat.testBit 0x318a3a1ab503a5199af99fc801f40814896f14d279084220aa782ba3876dc2e4731a47c383f20b9dd401e8e095368c3a310f1eba8287a8ea10450a28187c98983a74465c104085a2441e16372064db51c103b72a1870c562840eb101901a22088902c41c10700842a86de8949b825a88272265f028a353e1053a93ee0ce28fa0c8af0880e8225f83a80abe43a8e82686991a1d5890ebdd609c29a0500689cb26446c005022e8db0461d125e245c2114cc8411e974234b8125400ba1162a5125f59580935080e41731738f40ec2acc0c0f86a6d3150d3600410db40c9f863487da5264f8aa6e8ac4002c2290ce5210c616f8c3c2877043a9925604286a07800e5f32514b64db333f51ab8201a5ca5d90eb44ba11229830a92009893c8c262d9a178273684081846cf5269d390490016f36304a0272a091525441ac40f628021b29429a408070851b3aae09485a4438a522b125d119043e04c148410e96108c809857190c1008510158620d0659ca2c0c3579748c2c4879518000470412c184433601557215310611b9459571447ec584a010900072b0b8226008461e052db28f6891890d12180401904b00744a14c0806826dd12428b82103445ea0a810120295ecf7c244aa80412c8200ec1352179fe22a298e2d005289e08827a1085a5f00a872b85074422867c54b834d3cb0e1d6c62c7987d03354d29881d51a50fc90689a389af05274c30182291b0c49bcebb79b19fc67714e495882654c9b88f23442469882a0d8c2d725844a40732207d3c1e188031f5fd04c01a548e82314e1b3253c6c447c1e24b32a9064d3f5e2e4c39aea1e33538407600a0e9221907fd1daa607000b00b7252f16b9da7a7facc82fab0873a06cd6e22e9cf008ee8989209ce084a11168b43101608510028054596015e554070c8522512642436d604d3c51034f6d6c317872a19a0610020453346831264a0112c4306d5d04c8c2ae4cd80fb54469196052247b8b095ce0388dd291eb248e010ba1a080348ac350e09804f6983dd33d722206144aa863d899018207144d5f83a2a1282c1bf732bb704a90185368fd5084065ab2c06a3b1f1b40e00831a8778a0067acd856c48da761899ca7ad0e60d28a62de860c780f203d0061350007349ecc942a050e1443b5319c94d0001661c44b7a642b3031211f243449c120050ef8fd56d970681004af9307474c415cba00401d6a7c6181a11703b05c88f293df60a5ba05922847e0472960759a4558e690a31d1dca42a11e6c09b20246eb99ebc2cc564d01c1ca052605b5409aede30f4af549399222e008d809dd2c5e221854d3c37a1de6284542cfa88e872208331defe0ea0513d32b9fd24a4e85158b0cc47fa74b5e245c114815e0628374710080b39aee8197400206a124114d22d30774f0c4eac0c70660fe00228a0e0277780c222a0b811f16d025042000c17bd9cfa2e679fa003e9d24e8a023088200b3ea321229788112ab0108960083a0582e4c2980640d44902861d6ee688a985936ade81e856614283cc24d268d89940809818920955624850379863111d337811060805c94840a8ed340115930cae29964d2a200a130284541ba8ed047125f0720a51363b8a419a271b213b05008a9e291288c20830fe59041c24028801580a65d94016024580120240d884092d239704cc33b3b20420826646931d44e6a3109a0319308dde36da400e4bc9f1245400b104ac3025dec0a445222fb000a2e00185710ea026907615b86202dc184d40fd83001903a410bb3a8f003a9a3e1080ab9c230603993013584910172a3d50e1884740dd5226d631530ad93b2188581a3045081a0418689b65029b70e41d45d095433b12f503d4012dd91447ba5498784fc0b6190c50c149800d88ec6e37150d25584c1a3949b544889405800256d6a6032b66a48280ea9c02c12ac2cb15850e901d0398009334c5a88b30167cc8e79d2f4807c544664430e510000b43d5485547b60d380921b928ad7104103fb823e8881791d14164aba89000cfa00d44864296a0115100521ba319d69661b48c715211d9a8a3902015524635009858ce7401204d21242c3421361340d4e610ad8a8d606704872709e6fbf80111534d2ea2a432b420eca7c9f42c5b6ede3932588a6fb69c4ea841c120d984a8311164fa96c1c31c6f761c5494a934493008c2cecc30ae1dcd65138706c12863a54804cbc01fd52856ab70a30484a1a757445317e21d5494380ea02d9119f14019a338d84bc495bb12811193e897204e136b25a5d48822258148bf80c20a0064118380c72962718c7f0882006a2a01687f88ca411eb32f21c021855493e1525230ad47119216bf1b150452551810dd927082cc7d0408a4a3048c13940d250216d3045b0c40912e90968c35d015a64df412ad9318624378af7300883224197860861043915248261628131d862846c890b548f8728a2ba010e3c3e4a4f6250681a990d82542c9230419326fd7123f052e32d368a32f104201193b16590b08043c004554343211b62dc89121da412b53de0a4020d62752a9a264d8410458b6862a4bab2b3e81406b92b46442a620a6e0040a2824841943420000550873922904153c44111c6d2240aee62f96426492201f0d7825050d1c7bc20943874e2592210919442700e37b14e402144460129ce14c510382c93121436e85a1f924821466b218d9179c812f8d339a7643eab (((1124762496719463835 * x + 1795607391544000458) % 2305843009213693951) % 15514)
  let b1 := Nat.testBit 0xf1910bb5143ca54693fa936d022080cd6401078e5984a80c110801168e380420120fa240586f8945ca721924448cd351d7254115c12401701010f696ed981d01c0215a3004e1da9c3513b2444bc5906e35091f4f2b252f2d7623a74d1dafc128806fd1382983e5b777c5d05616c0480d0ab0d0c2584ea1d31cc49cc6db0a820e70850c443ea212a8fc894b51120a310b51a0d10300c8d6e300800621c12c0860dbc531c7a82d7cf109b83498ce91060a5fea8b954191a24caa2456a263d2222245ad20b8286040bd1a0bd9dd9ed070a820e22b889a49a304187d801871e48c816a8d9bec91028940887853b0994021925973c641b3a87526a43bc60254415534336c25ab07289a07426fc4b4c5da281d5c1ba048729e4c83e05f9102bf8bf03a109969e6a8444c31a884453f64c32a93d2123c4a36ef86c80bb40386a5253832a32229d494c860c8320f8810104bbca25008b03e5a500c50551edac85043f17687018a8c2160850205b4f0831fb25a96e74250187c9c03e8a01ce5351215455865b349ac1f14c62ad45c2e5a8013cc67053805f808526008abc14d49c044db77c1d9a1a551c0059616b05cacfc1b01048dc0c0a474585c622716432e4d4cd52055596520247813f3424e01e849c694655b3368c4bc90320802d1451510ee84542964774818802203061d40011198682a3418e047c0296ad9d45e20c6f9829ac14483ac463b4e17f8a109dd442b8c8415421120c25105660a23843510f0f24016f34c6211c8980613a6844ea5204a9661a2d4cc9086e9e522a800600ca8027393a0a54866a805f0347347e58e8f95eac4fa330289c511d9843821420c833c162c3131f0069c038e4dbe791d1471e81054c3101419a24e16c0a68121881332a0c516b566149288b14944e311724e524b1e6d0501a089509ea9244e6640c2610008c44848d07868cc12c40512219a80ede9fba6742940b78a154423cb10e3c41624287781e196180804e52000166803f2d507e4264f3caeab1570309c8b200b1000aa20b0091444e7c02402757d5840218029e8778ee2943c240c5a0e031c6b0e04604e8e060374c00e8404004f062449396caacace301f8820c84a64d9a022132e4ca07b630335c9ecbe22cb02632164c62d4951f2d00f938299ac3133ac0168fa1535c88d5452003452c021ad6412b31b033d482600c1868e63bc248a09c3d5029310cf3d829e099a249101600a438a289d69575900603a8645e4c8c08eced2930618196c232c37628e17031d896ae3a8317031a825ca419e2d07a73a64d45638283505421f80b1d59c815341443c4ed06817500210e952a88162bb108691008e87c020ac07740a4e161444344929f05c1fc118659b544170227110f180d516744721fa3579034027d1702c11188089299ca621678c84d307b1771d202592102a29ae6ce0b804c85d80204deaa908e00c2a9e8abbf8c4757ca32b5126511189ace8830040a242f1af024470cc70eaa02540830977a000b220402d0291621e095040b9b8c48e3f8b0d36249c803151840430169a848054ac8164d478b115d2a5d3a1c12c042b9ac10718458a01fc08f6082983202701c0e1b422eccb00852fe5503c9404520322a85086a0c2c122089b1bd4890192c70b4c1426a18a0c0d18d2a27c00a00cb6d9f5132cd601667160231dd1479a38a34c020a901ea083a3a04a4447845525dc1410a582251de33107059ed301502100e4ce8460090101949b6116c914226450aae990c69bd5baf18091c9c9784b1241ea9230492f0d5a954105a89099d07604280d290df10c41ed3060c0401651564508aa06a1a0100818b1334a88c11c14ac2e2b15d5d41e613650d09846928c095b01959d18c1604008002660c448d994078498539821b4210a3c109c91dd7912c321208e2016b0e0402b8035429c31852405f02c1e0071e0e223aab612c00123002009d2b00b3d962281524e6a0e06b20b35968679c0646fed2f048a989c336891283d9a26a00c45ec8aebb5edb248485061539177109078f2d38f18272178520f2345caca138702ac6058d6e660a379a08461d1702c311e15290078b20cd0b2068200b8449432c776f18390041ed65042a5ba89783806978cb27605d1d030c6cb0c8b619139a2828cc646ac66076d72a1006946907904518ab54134f3ca81b226d1d5d1038f447d280c7e231a19ecb32006e261e6353d4529812638816a8841132051212a70c0744050f008f6439e4001c0335c023030020825f15e50a34dd61890a8408000029051810b511a1a6b21c8e8424aaac55e286de1393f60992c6813a8a3c2b4871b9048184cd43748e334405b746507051a492ba5928acbe0902a2429a50ecc2c95cc4c7894053eaebd3701ad0f9decd282b9bf0a2784059512c06c72989f9a064d66c941a11505da9998e41838480748070788d49113ea6913b455c84621a1a5c5006076828b16d230800000a0150802531903a7026a6610900d0881141410645045068090a594020666a20de40900c58d0042178396c410a3079a05c01c307c0025067ffb9a657580846162a6cd0ea02217e3909a123816d9ea0282098a929d9ad00602300d20f08608192b0970734146291833106898456006a14c5c04514c065209672082b959a15e91c5110a2a0eb30f2695200d32369b7c2892700c450aa6459e172c94626c6a0821b0a899d861a12802a41d39197bf6 (((336417745068270177 * x + 884790697189839934) % 2305843009213693951) % 15514)
  let b2 := Nat.testBit 0x1185b38401a00a364a49c0880493561bf141da88b1034d06cc120542f3b98e30884085010ca1c2e3044f0825da4c0179f02f40190b266a0408f34c48ba587a851830806c455023f96251e498876f11436509b402f3833f61302ea57aa9f29312989ac044c3281dc0e6d19e94200381046b60a99f629704910100aa08e2a7131b00c248d9b41660a1182620a76e43808a470874a21486a42204a1687a30a15830132430380673c6e620011cbbc900aa28a1ae7a16684711f44680069c2a90262dacac89570a200b475cc041b440253660fd6a6710d142c0ed2a6c2180c9d24d20284639010e8410048402b0a8a380599538f10448b8a0307c230c50d2b097d39ba714225410f8be887390a4fc854c942a96008345108c19149b0e4946308048b013a4b038480d00264b0f04f83cea28b175e083da2712d64749021206161c7342020912e41e0a0f3160c7420852788005ec6512935b0d1b823d0da20d40249490894fb480301a58037a601399f2b4a3a84ca5008b40e32d91a3740e901c0a62c1c983378ee08e4128f167314b0818a817364002488180654c86608185f84619e4b0410a0eee032d8d5e4650f01f2fd078013418d043e1e1202e4e642c81a0541a4005f1a4b4a9082d0a1980a30dda391b6d94900c89ea51f49742c078095d8d8e4600ca0a81012d3840f155a8bd44144089d05160006899300d4134c845bd8201cb2a1030648c52f41b0838733542c601f1b208dd5406cc2f4a00a41488faa880902131ac88917134614102c11c0be0c09512420dbd8c0804484022bdb30002904242eaccd1889044ac62158a892fa11aaa1f4ad1444ad4f69070ee00e120502f00b05500c8199289cc103020d987c380b9c4eb3dcc33d58c40212881a885a11b28027a92a50308e6b3dba9fc76ed0c22f2f5baf5349412d9a929034764426212090f8dee880702a02c705c66fa6405dbd1701908505064b5182f03912c951008586a1d5242986040c1e7288edfa840020c1d119dc50657ac519d08b82013a26532ff10634100501a3602b370e24422aacc2804898a34c7409e039ae41a4121a9714902237a19beb187072be3b035862ed1ad418430a9082ce7112248e86f56c651242d46c765ce94a10a42a11914a64997ab1088a1d80dc84d488045d50bc3baa1089d93386015c3e6046242cc5d0181c4149e29adfa2842219529da03424b4066800286000325140a08820622cba4f9a00c5308b6f9202c364a48ca204c2fd4679714706c74a2374414424c5cd307883d4ff50650021967a040e0c8c0b114024bc49401417da344aa28e92813c670a26ca508830a2c6256be62f7381e1c0b1264709097c18d846074f60c55e458c07522893e9e25312599ab1c3060b0915c02848b40d08ec2465271794c8822127c505150fc2f8dd13ce99c088d1d0e6327916ae220c2f102837e01590a4247f41540b03238a49a834e25b9208249454cf1013400b52b92054066115330c403842a1dd4c0545f8ebca5d0a5b9755082bcf88a6d025507f28e6df00c0ec4003947a2a4c370029512c0c20c6448a4131a97e01c9017d6f0853ccc828aca4008792e9100561a08200141433f6f89004895c147a670c12194c96acb43a1114819e8818393543087b124a0139e280523e03c0c09a04360008a62c3cb1411b02d5b098c0ac812d5843be82ac11fb257a442891a3060298616582ac24000c81150136b80e2d8522815649ca4364a0c820d4133030a98700241c0c60c424d48650380620a550cfe0001a42a798c114092e9088c43481b11005788ca100509558ab01d2413869e2ca54693196924a739d009181446392e5ced14020122912c2d482c543700835408647a403461a20a95091a6892a39cae0b0a055382656c4cc46709654ab924d21619d8e2e18a46e31a22881c2ca395bdd0b0994980d41054515441619121a0242394aa1920008a08a0210c6022c16e70d50a126a8822ca883162858c4402852993c891b21b309d01aece64406cbb411b0052dc40c01200a232af1063b81383252331011c40a3965240d802150099b41057639e430a90c75bc2ca28a3216cd20191152c24264c491f30e4e0410aa04cdb74208484542b7d69f0cb066a8896082683cc31402859309c4bea5458a9f098c973d6ca12240808d01463d14e220200bc4a3e1bd073968a1ba95201e0190c0348ba80296646188360223004b304300b5b3092848b0ae581ff29f3e62a88a413c223d4b5489a18da4a9335b15a12218fa139989b059803a03150019d6cd7544906cbfdde02b69ac0a074901c7c51d167e66644a2b83119c74090306c989de9016923402814084b11680dc12e5c9e8a20a4437b4c0430570668750c6d44a43ec510c20e0eae229ef9b4e061266220cb26c702817daf486d043260539658c483095a1d85a082fe91024c9c110c7f0028111116c4262c08ee08700093775909e02e1501ab87481444a4803619493018151290d950209fc9d8e6c40f0eb9c9821835244108b65285222f64061e990129802461008fa12001a68e9345422e608880e2ebc2d3d090c3269c519d75c23def716851162244a1b01ca10d0501a0cf2648004a90b659486c262090c0a00e910257309e518104049a2150b0e051dc0682bf15100162c4d45b021d305044b148d81af7c8d5f813fc62b9616113480a46a2b5846b1b0142b450020918c6fd0c22d64eeb058c7d4c0 (((868486048532546628 * x + 1452141792998233462) % 2305843009213693951) % 15514)
  xor (xor b0 b1) b2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/305ce9bb707b48e7fa50bd6cc6c8a2fefbacba94/reductions/Erdos366.erdos_366.variants.weaker.R2.lean#L22-L60 (via LTS Wiki)
private theorem cube_full_factors {n : ℕ} (hn : 0 < n) (hf : Cubefull n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^3*b^4*c^5 := by
  let e := n.factorization
  let A (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let B (p : ℕ) := if e p % 3 = 1 then p else 1
  let C (p : ℕ) := if e p % 3 = 2 then p else 1
  let P := n.primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primeFactors.mp h).1
  have hpos (p : ℕ) (h : p ∈ P) := (hp p h).pos
  have hA : 0 < ∏ p ∈ P, A p := Finset.prod_pos (fun p h => pow_pos (hpos p h) _)
  have hB : 0 < ∏ p ∈ P, B p := Finset.prod_pos (fun p h => by dsimp [B]; split; exact hpos p h; decide)
  have hC : 0 < ∏ p ∈ P, C p := Finset.prod_pos (fun p h => by dsimp [C]; split; exact hpos p h; decide)
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,∏ p ∈ P,C p,hA,hB,hC,?_⟩
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  change (∏ p ∈ P,p ^ e p) = _
  apply prod_congr rfl
  intro p hpP
  have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
  have hnorm (j : ℕ) (hj : j < 3) (h : e p % 3 = j) :
      e p = (e p/3 - if j=0 then 0 else 1)*3 +
        (if j=1 then 4 else 0) + (if j=2 then 5 else 0) := by
    interval_cases j <;> simp_all <;> omega
  have hmod : e p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases hz : e p % 3 = 0
  · have h : (e p/3)*3 = e p := by omega
    simp [A,B,C,hz,← pow_mul,h]
  by_cases ho : e p % 3 = 1
  · simp [A,B,C,ho,← pow_mul,← pow_add]
    congr 1
    have h := hnorm _ (by norm_num) ho
    simp at h
    omega
  have ht : e p % 3 = 2 := by omega
  simp [A,B,C,ht,← pow_mul,← pow_add]
  congr 1
  have h := hnorm _ (by norm_num) ht
  simp at h
  omega


private def rowBlock (depth first : ℕ) : Bool :=
  scan (fun _ => true) (checkC color) depth first

private theorem rows_combine {k x : ℕ} (left : rowBlock k x = true)
    (right : rowBlock k (x+2^k) = true) : rowBlock (k+1) x = true := by
  change (false || (rowBlock k x && rowBlock k (x+2^k))) = true
  rw [left,right]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block0 : rowBlock 0 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block1 : rowBlock 0 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block2 : rowBlock 1 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block3 : rowBlock 2 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block4 : rowBlock 3 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block5 : rowBlock 4 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block6 : rowBlock 5 33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block7 : rowBlock 6 65 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem block8 : rowBlock 7 129 = true := by decide +kernel

private theorem allBlocks : rowBlock 8 1 = true := (rows_combine (k := 7) (x := 1) (rows_combine (k := 6) (x := 1) (rows_combine (k := 5) (x := 1) (rows_combine (k := 4) (x := 1) (rows_combine (k := 3) (x := 1) (rows_combine (k := 2) (x := 1) (rows_combine (k := 1) (x := 1) (rows_combine (k := 0) (x := 1) block0 block1) block2) block3) block4) block5) block6) block7) block8)

private theorem checked_row (c : ℕ) (pos : 0 < c) (hi : c ≤ 251) : checkC color c = true :=
  scan_spec (fits := fun _ => true) (pred := checkC color) (lo := 1) (i := c) (depth := 8)
    allBlocks pos (by norm_num; omega) (fun _ _ => rfl)

/-- Every pair of positive consecutive cubefull integers starts above one trillion. -/
theorem no_pair_le_trillion {n : ℕ} (hn : 0 < n) (hle : n ≤ 1000000000000)
    (f : Cubefull n) (g : Cubefull (n+1)) : False := by
  have table {v : ℕ} (pos : 0 < v) (le : v ≤ limit) (full : Cubefull v) : mark color v = true := by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := cube_full_factors pos full
    rw [Nat.mul_assoc] at le ⊢
    exact from_checks color checked_row ha hb hc le
  apply incompatible color n
  · exact table hn (by dsimp [limit]; omega) f
  · exact table (by omega) (by dsimp [limit]; omega) g

end CubeCheck

#print axioms CubeCheck.no_pair_le_trillion
