/-
Erdős Problem #677 — Zero-Subgoal Leaf Closing High-m Quadratic Strip in [2^30, 2^31]
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1
import Mathlib

-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

namespace Erdos677HighMFiniteBand2pow30To2pow32

open Finset Nat

-- =============================================================================
-- SECTION 1: SINGLE PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 65537^2 = 4295098369
-- =============================================================================

private def primorial257 : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private def primorial1021 : ℕ := 0x2e16ef8db13d17ba0ec495ac94af7e32d212746d9b4b7889e510c254a3b5453e323574996aff05e586dde9e4d3d333f02f02316fd2d33be863f2acc52b578c6420624735fcf67b4aaa9a48b7d593de5fcaf81a676c34ad5e6804c7762b9498cd074d21d4348213a5e96d6a1ef86f541e6e67067afbf79a8d4ff24428876b8b7cd0e48dd6dc90b49c3a845b5c3d719424bf75ba7dd9718f121c4afc90a5c91ec1539a965ba6cf44298447c515eb58b0e9a

private def primorial65537 : ℕ := 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

private def fastPrime65537 (p : ℕ) : Bool :=
  decide (65537 ≤ p) && decide (p < 4295098369) && (Nat.gcd p primorial65537 == 1)

private lemma minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    have h1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hne1 : 1 ≠ p / q := by
      intro h
      rw [← h, one_mul] at hmul
      exact hnp (hmul ▸ hq_prime)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne1)
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ d ∈ L, q ∣ d := by
  intro L
  induction L with
  | nil =>
      intro h
      simp only [List.prod_nil] at h
      exact absurd h hq.not_dvd_one
  | cons a t ih =>
      intro h
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨d, hd, hqd⟩ := ih ht
        exact ⟨d, by simp [hd], hqd⟩

private lemma primorial257_eq_prod :
    primorial257 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).prod := by
  decide

private lemma gcd_primorial257_eq_one {q : ℕ} (hq : q.Prime) (hge : 257 ≤ q) :
    Nat.gcd q primorial257 = 1 := by
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd q primorial257) (Nat.gcd_dvd_left q primorial257) with h1 | hqeq
  · exact h1
  · have hdvd : q ∣ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).prod := by
      rw [← primorial257_eq_prod, ← hqeq]
      exact Nat.gcd_dvd_right q primorial257
    obtain ⟨d, hd_mem, hqd⟩ := prime_dvd_list_prod hq _ hdvd
    have hd_bounds : 0 < d ∧ d < 257 :=
      (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ), 0 < x ∧ x < 257) d hd_mem
    have hq_le : q ≤ d := Nat.le_of_dvd hd_bounds.1 hqd
    omega

private lemma prime_lt_257_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 257) :
    q ∣ primorial65537 := by
  have hok : ∀ j : Fin 257,
      (2 ≤ j.1 ∧ (j.1 ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), j.1 % d ≠ 0)) →
      primorial65537 % j.1 = 0 := by
    decide +kernel
  have hcond : 2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), q % d ≠ 0) := by
    refine ⟨hq.two_le, ?_⟩
    by_cases h13 : q ≤ 13
    · left
      have h2 : 2 ≤ q := hq.two_le
      have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h8 : q ≠ 8 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h10 : q ≠ 10 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h12 : q ≠ 12 := fun h => absurd (h ▸ hq) (by decide +kernel)
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      intro d hd h0
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hd_bounds : 2 ≤ d ∧ d ≤ 13 :=
        (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), 2 ≤ x ∧ x ≤ 13) d hd
      rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  exact Nat.dvd_of_mod_eq_zero (hok ⟨q, hlt⟩ hcond)

private abbrev PD (a b : ℕ) : Prop :=
  ∀ {q : ℕ}, a ≤ q → q < b → Nat.gcd q primorial257 = 1 → q ∣ primorial65537

private lemma pchunk (a w : ℕ)
    (h : ∀ j : Fin w, Nat.gcd (a + j.1) primorial257 = 1 → primorial65537 % (a + j.1) = 0) :
    PD a (a + w) := by
  intro q ha hb hgcd
  have hqeq : a + (q - a) = q := by omega
  have hres := h ⟨q - a, by omega⟩
  dsimp only at hres
  rw [hqeq] at hres
  exact Nat.dvd_of_mod_eq_zero (hres hgcd)

private lemma pm {a b c : ℕ} (h1 : PD a b) (h2 : PD b c) : PD a c := by
  intro q ha hc hgcd
  by_cases hb : q < b
  · exact h1 ha hb hgcd
  · exact h2 (by omega) hc hgcd

private lemma pm8 {a b c d e f g h i : ℕ}
    (h1 : PD a b) (h2 : PD b c) (h3 : PD c d) (h4 : PD d e)
    (h5 : PD e f) (h6 : PD f g) (h7 : PD g h) (h8 : PD h i) : PD a i :=
  pm (pm (pm h1 h2) (pm h3 h4)) (pm (pm h5 h6) (pm h7 h8))

set_option maxRecDepth 4096 in
private lemma s1 : PD 257 769 := pchunk 257 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s2 : PD 769 1281 := pchunk 769 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s3 : PD 1281 1793 := pchunk 1281 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s4 : PD 1793 2305 := pchunk 1793 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s5 : PD 2305 2817 := pchunk 2305 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s6 : PD 2817 3329 := pchunk 2817 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s7 : PD 3329 3841 := pchunk 3329 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s8 : PD 3841 4353 := pchunk 3841 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s9 : PD 4353 4865 := pchunk 4353 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s10 : PD 4865 5377 := pchunk 4865 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s11 : PD 5377 5889 := pchunk 5377 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s12 : PD 5889 6401 := pchunk 5889 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s13 : PD 6401 6913 := pchunk 6401 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s14 : PD 6913 7425 := pchunk 6913 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s15 : PD 7425 7937 := pchunk 7425 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s16 : PD 7937 8449 := pchunk 7937 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s17 : PD 8449 8961 := pchunk 8449 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s18 : PD 8961 9473 := pchunk 8961 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s19 : PD 9473 9985 := pchunk 9473 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s20 : PD 9985 10497 := pchunk 9985 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s21 : PD 10497 11009 := pchunk 10497 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s22 : PD 11009 11521 := pchunk 11009 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s23 : PD 11521 12033 := pchunk 11521 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s24 : PD 12033 12545 := pchunk 12033 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s25 : PD 12545 13057 := pchunk 12545 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s26 : PD 13057 13569 := pchunk 13057 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s27 : PD 13569 14081 := pchunk 13569 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s28 : PD 14081 14593 := pchunk 14081 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s29 : PD 14593 15105 := pchunk 14593 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s30 : PD 15105 15617 := pchunk 15105 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s31 : PD 15617 16129 := pchunk 15617 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s32 : PD 16129 16641 := pchunk 16129 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s33 : PD 16641 17153 := pchunk 16641 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s34 : PD 17153 17665 := pchunk 17153 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s35 : PD 17665 18177 := pchunk 17665 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s36 : PD 18177 18689 := pchunk 18177 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s37 : PD 18689 19201 := pchunk 18689 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s38 : PD 19201 19713 := pchunk 19201 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s39 : PD 19713 20225 := pchunk 19713 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s40 : PD 20225 20737 := pchunk 20225 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s41 : PD 20737 21249 := pchunk 20737 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s42 : PD 21249 21761 := pchunk 21249 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s43 : PD 21761 22273 := pchunk 21761 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s44 : PD 22273 22785 := pchunk 22273 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s45 : PD 22785 23297 := pchunk 22785 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s46 : PD 23297 23809 := pchunk 23297 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s47 : PD 23809 24321 := pchunk 23809 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s48 : PD 24321 24833 := pchunk 24321 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s49 : PD 24833 25345 := pchunk 24833 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s50 : PD 25345 25857 := pchunk 25345 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s51 : PD 25857 26369 := pchunk 25857 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s52 : PD 26369 26881 := pchunk 26369 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s53 : PD 26881 27393 := pchunk 26881 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s54 : PD 27393 27905 := pchunk 27393 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s55 : PD 27905 28417 := pchunk 27905 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s56 : PD 28417 28929 := pchunk 28417 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s57 : PD 28929 29441 := pchunk 28929 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s58 : PD 29441 29953 := pchunk 29441 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s59 : PD 29953 30465 := pchunk 29953 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s60 : PD 30465 30977 := pchunk 30465 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s61 : PD 30977 31489 := pchunk 30977 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s62 : PD 31489 32001 := pchunk 31489 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s63 : PD 32001 32513 := pchunk 32001 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s64 : PD 32513 33025 := pchunk 32513 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s65 : PD 33025 33537 := pchunk 33025 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s66 : PD 33537 34049 := pchunk 33537 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s67 : PD 34049 34561 := pchunk 34049 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s68 : PD 34561 35073 := pchunk 34561 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s69 : PD 35073 35585 := pchunk 35073 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s70 : PD 35585 36097 := pchunk 35585 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s71 : PD 36097 36609 := pchunk 36097 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s72 : PD 36609 37121 := pchunk 36609 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s73 : PD 37121 37633 := pchunk 37121 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s74 : PD 37633 38145 := pchunk 37633 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s75 : PD 38145 38657 := pchunk 38145 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s76 : PD 38657 39169 := pchunk 38657 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s77 : PD 39169 39681 := pchunk 39169 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s78 : PD 39681 40193 := pchunk 39681 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s79 : PD 40193 40705 := pchunk 40193 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s80 : PD 40705 41217 := pchunk 40705 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s81 : PD 41217 41729 := pchunk 41217 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s82 : PD 41729 42241 := pchunk 41729 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s83 : PD 42241 42753 := pchunk 42241 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s84 : PD 42753 43265 := pchunk 42753 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s85 : PD 43265 43777 := pchunk 43265 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s86 : PD 43777 44289 := pchunk 43777 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s87 : PD 44289 44801 := pchunk 44289 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s88 : PD 44801 45313 := pchunk 44801 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s89 : PD 45313 45825 := pchunk 45313 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s90 : PD 45825 46337 := pchunk 45825 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s91 : PD 46337 46849 := pchunk 46337 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s92 : PD 46849 47361 := pchunk 46849 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s93 : PD 47361 47873 := pchunk 47361 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s94 : PD 47873 48385 := pchunk 47873 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s95 : PD 48385 48897 := pchunk 48385 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s96 : PD 48897 49409 := pchunk 48897 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s97 : PD 49409 49921 := pchunk 49409 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s98 : PD 49921 50433 := pchunk 49921 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s99 : PD 50433 50945 := pchunk 50433 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s100 : PD 50945 51457 := pchunk 50945 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s101 : PD 51457 51969 := pchunk 51457 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s102 : PD 51969 52481 := pchunk 51969 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s103 : PD 52481 52993 := pchunk 52481 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s104 : PD 52993 53505 := pchunk 52993 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s105 : PD 53505 54017 := pchunk 53505 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s106 : PD 54017 54529 := pchunk 54017 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s107 : PD 54529 55041 := pchunk 54529 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s108 : PD 55041 55553 := pchunk 55041 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s109 : PD 55553 56065 := pchunk 55553 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s110 : PD 56065 56577 := pchunk 56065 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s111 : PD 56577 57089 := pchunk 56577 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s112 : PD 57089 57601 := pchunk 57089 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s113 : PD 57601 58113 := pchunk 57601 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s114 : PD 58113 58625 := pchunk 58113 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s115 : PD 58625 59137 := pchunk 58625 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s116 : PD 59137 59649 := pchunk 59137 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s117 : PD 59649 60161 := pchunk 59649 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s118 : PD 60161 60673 := pchunk 60161 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s119 : PD 60673 61185 := pchunk 60673 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s120 : PD 61185 61697 := pchunk 61185 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s121 : PD 61697 62209 := pchunk 61697 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s122 : PD 62209 62721 := pchunk 62209 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s123 : PD 62721 63233 := pchunk 62721 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s124 : PD 63233 63745 := pchunk 63233 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s125 : PD 63745 64257 := pchunk 63745 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s126 : PD 64257 64769 := pchunk 64257 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s127 : PD 64769 65281 := pchunk 64769 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s128 : PD 65281 65537 := pchunk 65281 256 (by decide +kernel)

private lemma all_sp_257_to_65537 : PD 257 65537 :=
  pm (pm8 (pm8 s1 s2 s3 s4 s5 s6 s7 s8) (pm8 s9 s10 s11 s12 s13 s14 s15 s16) (pm8 s17 s18 s19 s20
    s21 s22 s23 s24) (pm8 s25 s26 s27 s28 s29 s30 s31 s32) (pm8 s33 s34 s35 s36 s37 s38 s39 s40)
    (pm8 s41 s42 s43 s44 s45 s46 s47 s48) (pm8 s49 s50 s51 s52 s53 s54 s55 s56) (pm8 s57 s58 s59 s60
    s61 s62 s63 s64)) (pm8 (pm8 s65 s66 s67 s68 s69 s70 s71 s72) (pm8 s73 s74 s75 s76 s77 s78 s79
    s80) (pm8 s81 s82 s83 s84 s85 s86 s87 s88) (pm8 s89 s90 s91 s92 s93 s94 s95 s96) (pm8 s97 s98
    s99 s100 s101 s102 s103 s104) (pm8 s105 s106 s107 s108 s109 s110 s111 s112) (pm8 s113 s114 s115
    s116 s117 s118 s119 s120) (pm8 s121 s122 s123 s124 s125 s126 s127 s128))

private lemma prime_lt_65537_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 65537) :
    q ∣ primorial65537 := by
  by_cases h257 : q < 257
  · exact prime_lt_257_dvd_primorial hq h257
  · exact all_sp_257_to_65537 (by omega) hlt (gcd_primorial257_eq_one hq (by omega))

private lemma fast_prime_ge_65537_sound {p : ℕ} (hp : fastPrime65537 p = true) : p.Prime := by
  unfold fastPrime65537 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨⟨hge, hlt⟩, hg⟩
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  have hsq := minFac_mul_self_le hp2 hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_lt : p.minFac < 65537 := by nlinarith
  have hdvdP := prime_lt_65537_dvd_primorial hq_prime hq_lt
  exact hq_prime.not_dvd_one (hg ▸ Nat.dvd_gcd hq_dvd hdvdP)

-- =============================================================================
-- SECTION 2: COMPACT PRIME-WITNESS DELTA-LADDER ENGINE AND BLOCK-LCM CLOSURE
-- =============================================================================

private lemma bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa [Bool.and_eq_true] using h

private def deltaStep (a d : ℕ) : Bool :=
  fastPrime65537 (a + d) && decide (0 < d) && decide (4 * (d - 1) ^ 2 < a)

private def findStep (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d =>
      match (Nat.gcd (a + d) primorial1021 == 1) && deltaStep a d with
      | true => d
      | false => findStep a fuel (d - 2)

private lemma findStep_sound (a : ℕ) :
    ∀ (fuel d : ℕ), 0 < findStep a fuel d → deltaStep a (findStep a fuel d) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hpos
      simp only [findStep] at hpos
      omega
  | succ f ih =>
      intro d
      unfold findStep
      cases hcond : ((Nat.gcd (a + d) primorial1021 == 1) && deltaStep a d) with
      | true =>
          intro _
          exact (bool_and_mp hcond).2
      | false =>
          intro hpos
          exact ih (d - 2) hpos

private def runAuto (d0 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | count + 1, lo =>
      match findStep lo 128 d0 with
      | 0 => 0
      | d + 1 => runAuto d0 count (lo + (d + 1))

private lemma runAuto_sound (d0 : ℕ) :
    ∀ (count lo hi : ℕ),
      runAuto d0 count lo = hi →
      ∀ m, lo ≤ m → m < hi →
      ∃ x d, deltaStep x d = true ∧ x ≤ m ∧ m < x + d := by
  intro count
  induction count with
  | zero =>
      intro lo hi hrun m hlo hhi
      simp only [runAuto] at hrun
      omega
  | succ c ih =>
      intro lo hi
      unfold runAuto
      cases hd : findStep lo 128 d0 with
      | zero =>
          intro hrun m _ hhi
          have h0 : 0 = hi := hrun
          omega
      | succ d' =>
          intro hrun m hlo hhi
          have hpos : 0 < findStep lo 128 d0 := by
            rw [hd]
            exact Nat.succ_pos d'
          have hstep : deltaStep lo (d' + 1) = true := by
            have hs := findStep_sound lo 128 d0 hpos
            rw [hd] at hs
            exact hs
          rcases lt_or_ge m (lo + (d' + 1)) with hlt | hge
          · exact ⟨lo, d' + 1, hstep, hlo, hlt⟩
          · exact ih (lo + (d' + 1)) hi hrun m hge hhi

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hp.dvd_mul.mp hmul
  · intro h
    rcases h with ha | hb
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ y ∈ s, p ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ y ∈ insert a s, p ∣ y
      rw [prime_dvd_lcm_iff hp, ih]
      constructor
      · intro h
        rcases h with hpa | ⟨y, hy, hpy⟩
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      · intro h
        rcases h with ⟨y, hy, hpy⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact Or.inl hpy
        · exact Or.inr ⟨y, hys, hpy⟩

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpm : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpm
  unfold Finset.lcmInterval at hpm
  have ⟨y, hy, hpy⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioc n (n + k))).mp hpm
  rw [Finset.mem_Ioc] at hmem hy
  have hle : p ≤ y := Nat.le_of_dvd (by omega) hpy
  omega

private abbrev StripClosed (lo hi : ℕ) : Prop :=
  ∀ {m n k : ℕ}, lo ≤ m → m < hi → m ≤ 4 * k ^ 2 → n + k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

private abbrev S := StripClosed

private lemma close_chunk {lo hi : ℕ} (d0 count : ℕ)
    (h : (runAuto d0 count lo == hi) = true) :
    StripClosed lo hi := by
  have hlast : runAuto d0 count lo = hi := beq_iff_eq.mp h
  intro m n k hlo hhi hm4k2 hnm
  obtain ⟨x, d, hstep, hxm, hmxd⟩ := runAuto_sound d0 count lo hi hlast m hlo hhi
  unfold deltaStep at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : (x + d).Prime := fast_prime_ge_65537_sound hs1.1
  have hd_pos : 0 < d := of_decide_eq_true hs1.2
  have hquad : 4 * (d - 1) ^ 2 < x := of_decide_eq_true hs12.2
  have hlt_sq : (d - 1) ^ 2 < k ^ 2 := by omega
  have hlt_k : d - 1 < k := by nlinarith
  have hy_le : x + d ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmxd, hy_le⟩) hnm

private lemma k {lo hi : ℕ} (d0 : ℕ)
    (h : (runAuto d0 80 lo == hi) = true) :
    S lo hi :=
  close_chunk d0 80 h

private lemma mrg {a b c : ℕ} (h1 : S a b) (h2 : S b c) : S a c := by
  intro m n k ha hc hm4k2 hnm
  by_cases hb : m < b
  · exact h1 ha hb hm4k2 hnm
  · exact h2 (by omega) hc hm4k2 hnm

private lemma m8 {a b c d e f g h i : ℕ}
    (h1 : S a b) (h2 : S b c) (h3 : S c d) (h4 : S d e)
    (h5 : S e f) (h6 : S f g) (h7 : S g h) (h8 : S h i) : S a i :=
  mrg (mrg (mrg h1 h2) (mrg h3 h4)) (mrg (mrg h5 h6) (mrg h7 h8))

-- =============================================================================
-- SECTION 3: QUADRATIC STRIP CHUNKS [1073741823, 4294978873) (1640 CHUNKS)
-- =============================================================================

private lemma c1 : S 1073741823 1075051493 := k 16384 (by decide +kernel)
private lemma c2 : S 1075051493 1076361329 := k 16394 (by decide +kernel)
private lemma c3 : S 1076361329 1077672131 := k 16404 (by decide +kernel)
private lemma c4 : S 1077672131 1078983721 := k 16414 (by decide +kernel)
private lemma c5 : S 1078983721 1080296099 := k 16424 (by decide +kernel)
private lemma c6 : S 1080296099 1081609481 := k 16434 (by decide +kernel)
private lemma c7 : S 1081609481 1082923801 := k 16444 (by decide +kernel)
private lemma c8 : S 1082923801 1084238741 := k 16454 (by decide +kernel)
private lemma c9 : S 1084238741 1085554573 := k 16464 (by decide +kernel)
private lemma c10 : S 1085554573 1086871211 := k 16474 (by decide +kernel)
private lemma c11 : S 1086871211 1088188393 := k 16484 (by decide +kernel)
private lemma c12 : S 1088188393 1089506237 := k 16494 (by decide +kernel)
private lemma c13 : S 1089506237 1090825409 := k 16504 (by decide +kernel)
private lemma c14 : S 1090825409 1092145303 := k 16514 (by decide +kernel)
private lemma c15 : S 1092145303 1093465753 := k 16524 (by decide +kernel)
private lemma c16 : S 1093465753 1094787017 := k 16534 (by decide +kernel)
private lemma c17 : S 1094787017 1096108921 := k 16544 (by decide +kernel)
private lemma c18 : S 1096108921 1097431847 := k 16554 (by decide +kernel)
private lemma c19 : S 1097431847 1098755401 := k 16564 (by decide +kernel)
private lemma c20 : S 1098755401 1100080049 := k 16574 (by decide +kernel)
private lemma c21 : S 1100080049 1101405113 := k 16584 (by decide +kernel)
private lemma c22 : S 1101405113 1102731083 := k 16594 (by decide +kernel)
private lemma c23 : S 1102731083 1104057961 := k 16604 (by decide +kernel)
private lemma c24 : S 1104057961 1105385761 := k 16614 (by decide +kernel)
private lemma c25 : S 1105385761 1106714053 := k 16624 (by decide +kernel)
private lemma c26 : S 1106714053 1108043351 := k 16634 (by decide +kernel)
private lemma c27 : S 1108043351 1109373521 := k 16644 (by decide +kernel)
private lemma c28 : S 1109373521 1110704249 := k 16654 (by decide +kernel)
private lemma c29 : S 1110704249 1112036179 := k 16664 (by decide +kernel)
private lemma c30 : S 1112036179 1113369013 := k 16674 (by decide +kernel)
private lemma c31 : S 1113369013 1114702387 := k 16684 (by decide +kernel)
private lemma c32 : S 1114702387 1116036563 := k 16694 (by decide +kernel)
private lemma c33 : S 1116036563 1117371457 := k 16704 (by decide +kernel)
private lemma c34 : S 1117371457 1118707159 := k 16714 (by decide +kernel)
private lemma c35 : S 1118707159 1120043773 := k 16724 (by decide +kernel)
private lemma c36 : S 1120043773 1121380987 := k 16734 (by decide +kernel)
private lemma c37 : S 1121380987 1122719053 := k 16744 (by decide +kernel)
private lemma c38 : S 1122719053 1124058017 := k 16754 (by decide +kernel)
private lemma c39 : S 1124058017 1125398111 := k 16764 (by decide +kernel)
private lemma c40 : S 1125398111 1126738787 := k 16774 (by decide +kernel)
private lemma c41 : S 1126738787 1128080209 := k 16784 (by decide +kernel)
private lemma c42 : S 1128080209 1129422509 := k 16794 (by decide +kernel)
private lemma c43 : S 1129422509 1130765369 := k 16804 (by decide +kernel)
private lemma c44 : S 1130765369 1132108997 := k 16814 (by decide +kernel)
private lemma c45 : S 1132108997 1133453623 := k 16824 (by decide +kernel)
private lemma c46 : S 1133453623 1134798923 := k 16834 (by decide +kernel)
private lemma c47 : S 1134798923 1136144851 := k 16844 (by decide +kernel)
private lemma c48 : S 1136144851 1137491651 := k 16854 (by decide +kernel)
private lemma c49 : S 1137491651 1138839323 := k 16864 (by decide +kernel)
private lemma c50 : S 1138839323 1140187753 := k 16874 (by decide +kernel)
private lemma c51 : S 1140187753 1141537261 := k 16884 (by decide +kernel)
private lemma c52 : S 1141537261 1142887591 := k 16894 (by decide +kernel)
private lemma c53 : S 1142887591 1144238651 := k 16904 (by decide +kernel)
private lemma c54 : S 1144238651 1145590637 := k 16914 (by decide +kernel)
private lemma c55 : S 1145590637 1146942857 := k 16924 (by decide +kernel)
private lemma c56 : S 1146942857 1148296249 := k 16934 (by decide +kernel)
private lemma c57 : S 1148296249 1149650443 := k 16944 (by decide +kernel)
private lemma c58 : S 1149650443 1151005483 := k 16954 (by decide +kernel)
private lemma c59 : S 1151005483 1152361141 := k 16964 (by decide +kernel)
private lemma c60 : S 1152361141 1153717567 := k 16974 (by decide +kernel)
private lemma c61 : S 1153717567 1155074803 := k 16984 (by decide +kernel)
private lemma c62 : S 1155074803 1156432903 := k 16994 (by decide +kernel)
private lemma c63 : S 1156432903 1157791879 := k 17004 (by decide +kernel)
private lemma c64 : S 1157791879 1159151561 := k 17014 (by decide +kernel)
private lemma c65 : S 1159151561 1160511983 := k 17024 (by decide +kernel)
private lemma c66 : S 1160511983 1161873217 := k 17034 (by decide +kernel)
private lemma c67 : S 1161873217 1163235191 := k 17044 (by decide +kernel)
private lemma c68 : S 1163235191 1164598129 := k 17054 (by decide +kernel)
private lemma c69 : S 1164598129 1165961917 := k 17064 (by decide +kernel)
private lemma c70 : S 1165961917 1167326681 := k 17074 (by decide +kernel)
private lemma c71 : S 1167326681 1168691983 := k 17084 (by decide +kernel)
private lemma c72 : S 1168691983 1170057743 := k 17094 (by decide +kernel)
private lemma c73 : S 1170057743 1171424543 := k 17104 (by decide +kernel)
private lemma c74 : S 1171424543 1172792281 := k 17114 (by decide +kernel)
private lemma c75 : S 1172792281 1174160657 := k 17124 (by decide +kernel)
private lemma c76 : S 1174160657 1175529869 := k 17134 (by decide +kernel)
private lemma c77 : S 1175529869 1176899687 := k 17144 (by decide +kernel)
private lemma c78 : S 1176899687 1178270039 := k 17152 (by decide +kernel)
private lemma c79 : S 1178270039 1179641521 := k 17162 (by decide +kernel)
private lemma c80 : S 1179641521 1181013721 := k 17172 (by decide +kernel)
private lemma c81 : S 1181013721 1182386551 := k 17182 (by decide +kernel)
private lemma c82 : S 1182386551 1183760681 := k 17192 (by decide +kernel)
private lemma c83 : S 1183760681 1185135593 := k 17202 (by decide +kernel)
private lemma c84 : S 1185135593 1186511149 := k 17212 (by decide +kernel)
private lemma c85 : S 1186511149 1187887249 := k 17222 (by decide +kernel)
private lemma c86 : S 1187887249 1189264591 := k 17232 (by decide +kernel)
private lemma c87 : S 1189264591 1190642377 := k 17242 (by decide +kernel)
private lemma c88 : S 1190642377 1192021081 := k 17252 (by decide +kernel)
private lemma c89 : S 1192021081 1193400619 := k 17262 (by decide +kernel)
private lemma c90 : S 1193400619 1194780841 := k 17272 (by decide +kernel)
private lemma c91 : S 1194780841 1196162183 := k 17282 (by decide +kernel)
private lemma c92 : S 1196162183 1197544451 := k 17292 (by decide +kernel)
private lemma c93 : S 1197544451 1198927231 := k 17302 (by decide +kernel)
private lemma c94 : S 1198927231 1200310651 := k 17312 (by decide +kernel)
private lemma c95 : S 1200310651 1201695017 := k 17322 (by decide +kernel)
private lemma c96 : S 1201695017 1203080309 := k 17332 (by decide +kernel)
private lemma c97 : S 1203080309 1204466189 := k 17342 (by decide +kernel)
private lemma c98 : S 1204466189 1205852987 := k 17352 (by decide +kernel)
private lemma c99 : S 1205852987 1207240631 := k 17362 (by decide +kernel)
private lemma c100 : S 1207240631 1208629073 := k 17372 (by decide +kernel)
private lemma c101 : S 1208629073 1210018321 := k 17382 (by decide +kernel)
private lemma c102 : S 1210018321 1211408291 := k 17392 (by decide +kernel)
private lemma c103 : S 1211408291 1212799043 := k 17402 (by decide +kernel)
private lemma c104 : S 1212799043 1214190709 := k 17412 (by decide +kernel)
private lemma c105 : S 1214190709 1215582899 := k 17422 (by decide +kernel)
private lemma c106 : S 1215582899 1216976249 := k 17432 (by decide +kernel)
private lemma c107 : S 1216976249 1218370129 := k 17442 (by decide +kernel)
private lemma c108 : S 1218370129 1219764701 := k 17452 (by decide +kernel)
private lemma c109 : S 1219764701 1221160319 := k 17462 (by decide +kernel)
private lemma c110 : S 1221160319 1222556873 := k 17472 (by decide +kernel)
private lemma c111 : S 1222556873 1223953693 := k 17482 (by decide +kernel)
private lemma c112 : S 1223953693 1225351489 := k 17492 (by decide +kernel)
private lemma c113 : S 1225351489 1226750423 := k 17502 (by decide +kernel)
private lemma c114 : S 1226750423 1228149749 := k 17512 (by decide +kernel)
private lemma c115 : S 1228149749 1229550103 := k 17522 (by decide +kernel)
private lemma c116 : S 1229550103 1230951203 := k 17532 (by decide +kernel)
private lemma c117 : S 1230951203 1232353099 := k 17542 (by decide +kernel)
private lemma c118 : S 1232353099 1233755921 := k 17552 (by decide +kernel)
private lemma c119 : S 1233755921 1235159291 := k 17562 (by decide +kernel)
private lemma c120 : S 1235159291 1236563701 := k 17572 (by decide +kernel)
private lemma c121 : S 1236563701 1237969009 := k 17582 (by decide +kernel)
private lemma c122 : S 1237969009 1239375121 := k 17592 (by decide +kernel)
private lemma c123 : S 1239375121 1240781837 := k 17602 (by decide +kernel)
private lemma c124 : S 1240781837 1242189349 := k 17612 (by decide +kernel)
private lemma c125 : S 1242189349 1243597507 := k 17622 (by decide +kernel)
private lemma c126 : S 1243597507 1245006481 := k 17632 (by decide +kernel)
private lemma c127 : S 1245006481 1246416751 := k 17642 (by decide +kernel)
private lemma c128 : S 1246416751 1247827417 := k 17652 (by decide +kernel)
private lemma c129 : S 1247827417 1249238953 := k 17662 (by decide +kernel)
private lemma c130 : S 1249238953 1250651447 := k 17672 (by decide +kernel)
private lemma c131 : S 1250651447 1252064663 := k 17682 (by decide +kernel)
private lemma c132 : S 1252064663 1253478713 := k 17692 (by decide +kernel)
private lemma c133 : S 1253478713 1254893603 := k 17702 (by decide +kernel)
private lemma c134 : S 1254893603 1256309347 := k 17712 (by decide +kernel)
private lemma c135 : S 1256309347 1257725857 := k 17722 (by decide +kernel)
private lemma c136 : S 1257725857 1259142847 := k 17732 (by decide +kernel)
private lemma c137 : S 1259142847 1260560683 := k 17742 (by decide +kernel)
private lemma c138 : S 1260560683 1261979317 := k 17752 (by decide +kernel)
private lemma c139 : S 1261979317 1263398813 := k 17762 (by decide +kernel)
private lemma c140 : S 1263398813 1264819109 := k 17772 (by decide +kernel)
private lemma c141 : S 1264819109 1266240109 := k 17782 (by decide +kernel)
private lemma c142 : S 1266240109 1267661867 := k 17792 (by decide +kernel)
private lemma c143 : S 1267661867 1269084877 := k 17802 (by decide +kernel)
private lemma c144 : S 1269084877 1270508611 := k 17812 (by decide +kernel)
private lemma c145 : S 1270508611 1271932951 := k 17822 (by decide +kernel)
private lemma c146 : S 1271932951 1273358041 := k 17832 (by decide +kernel)
private lemma c147 : S 1273358041 1274784011 := k 17842 (by decide +kernel)
private lemma c148 : S 1274784011 1276211117 := k 17852 (by decide +kernel)
private lemma c149 : S 1276211117 1277638727 := k 17862 (by decide +kernel)
private lemma c150 : S 1277638727 1279067203 := k 17872 (by decide +kernel)
private lemma c151 : S 1279067203 1280496233 := k 17882 (by decide +kernel)
private lemma c152 : S 1280496233 1281926017 := k 17892 (by decide +kernel)
private lemma c153 : S 1281926017 1283356603 := k 17902 (by decide +kernel)
private lemma c154 : S 1283356603 1284788143 := k 17912 (by decide +kernel)
private lemma c155 : S 1284788143 1286220587 := k 17922 (by decide +kernel)
private lemma c156 : S 1286220587 1287653599 := k 17932 (by decide +kernel)
private lemma c157 : S 1287653599 1289087717 := k 17942 (by decide +kernel)
private lemma c158 : S 1289087717 1290522659 := k 17952 (by decide +kernel)
private lemma c159 : S 1290522659 1291957999 := k 17962 (by decide +kernel)
private lemma c160 : S 1291957999 1293394579 := k 17972 (by decide +kernel)
private lemma c161 : S 1293394579 1294831771 := k 17982 (by decide +kernel)
private lemma c162 : S 1294831771 1296269503 := k 17992 (by decide +kernel)
private lemma c163 : S 1296269503 1297708007 := k 18002 (by decide +kernel)
private lemma c164 : S 1297708007 1299147127 := k 18012 (by decide +kernel)
private lemma c165 : S 1299147127 1300587623 := k 18022 (by decide +kernel)
private lemma c166 : S 1300587623 1302028801 := k 18032 (by decide +kernel)
private lemma c167 : S 1302028801 1303470617 := k 18042 (by decide +kernel)
private lemma c168 : S 1303470617 1304913209 := k 18052 (by decide +kernel)
private lemma c169 : S 1304913209 1306356617 := k 18062 (by decide +kernel)
private lemma c170 : S 1306356617 1307801017 := k 18072 (by decide +kernel)
private lemma c171 : S 1307801017 1309246249 := k 18082 (by decide +kernel)
private lemma c172 : S 1309246249 1310692303 := k 18092 (by decide +kernel)
private lemma c173 : S 1310692303 1312138781 := k 18102 (by decide +kernel)
private lemma c174 : S 1312138781 1313586149 := k 18112 (by decide +kernel)
private lemma c175 : S 1313586149 1315034411 := k 18122 (by decide +kernel)
private lemma c176 : S 1315034411 1316483759 := k 18132 (by decide +kernel)
private lemma c177 : S 1316483759 1317933691 := k 18142 (by decide +kernel)
private lemma c178 : S 1317933691 1319384663 := k 18152 (by decide +kernel)
private lemma c179 : S 1319384663 1320836399 := k 18162 (by decide +kernel)
private lemma c180 : S 1320836399 1322288719 := k 18172 (by decide +kernel)
private lemma c181 : S 1322288719 1323741901 := k 18182 (by decide +kernel)
private lemma c182 : S 1323741901 1325195821 := k 18192 (by decide +kernel)
private lemma c183 : S 1325195821 1326650543 := k 18202 (by decide +kernel)
private lemma c184 : S 1326650543 1328106163 := k 18212 (by decide +kernel)
private lemma c185 : S 1328106163 1329562397 := k 18222 (by decide +kernel)
private lemma c186 : S 1329562397 1331019619 := k 18232 (by decide +kernel)
private lemma c187 : S 1331019619 1332477721 := k 18242 (by decide +kernel)
private lemma c188 : S 1332477721 1333936871 := k 18252 (by decide +kernel)
private lemma c189 : S 1333936871 1335396311 := k 18262 (by decide +kernel)
private lemma c190 : S 1335396311 1336856849 := k 18272 (by decide +kernel)
private lemma c191 : S 1336856849 1338318133 := k 18282 (by decide +kernel)
private lemma c192 : S 1338318133 1339779913 := k 18292 (by decide +kernel)
private lemma c193 : S 1339779913 1341242629 := k 18302 (by decide +kernel)
private lemma c194 : S 1341242629 1342706149 := k 18312 (by decide +kernel)
private lemma c195 : S 1342706149 1344170287 := k 18322 (by decide +kernel)
private lemma c196 : S 1344170287 1345635503 := k 18332 (by decide +kernel)
private lemma c197 : S 1345635503 1347101677 := k 18342 (by decide +kernel)
private lemma c198 : S 1347101677 1348568387 := k 18352 (by decide +kernel)
private lemma c199 : S 1348568387 1350035803 := k 18362 (by decide +kernel)
private lemma c200 : S 1350035803 1351504051 := k 18372 (by decide +kernel)
private lemma c201 : S 1351504051 1352973151 := k 18382 (by decide +kernel)
private lemma c202 : S 1352973151 1354443061 := k 18392 (by decide +kernel)
private lemma c203 : S 1354443061 1355913791 := k 18402 (by decide +kernel)
private lemma c204 : S 1355913791 1357385261 := k 18412 (by decide +kernel)
private lemma c205 : S 1357385261 1358857673 := k 18422 (by decide +kernel)
private lemma c206 : S 1358857673 1360331033 := k 18432 (by decide +kernel)
private lemma c207 : S 1360331033 1361804947 := k 18442 (by decide +kernel)
private lemma c208 : S 1361804947 1363279711 := k 18452 (by decide +kernel)
private lemma c209 : S 1363279711 1364755289 := k 18462 (by decide +kernel)
private lemma c210 : S 1364755289 1366231831 := k 18472 (by decide +kernel)
private lemma c211 : S 1366231831 1367708861 := k 18482 (by decide +kernel)
private lemma c212 : S 1367708861 1369186943 := k 18492 (by decide +kernel)
private lemma c213 : S 1369186943 1370665631 := k 18502 (by decide +kernel)
private lemma c214 : S 1370665631 1372145069 := k 18512 (by decide +kernel)
private lemma c215 : S 1372145069 1373625467 := k 18522 (by decide +kernel)
private lemma c216 : S 1373625467 1375106351 := k 18532 (by decide +kernel)
private lemma c217 : S 1375106351 1376588173 := k 18542 (by decide +kernel)
private lemma c218 : S 1376588173 1378070717 := k 18552 (by decide +kernel)
private lemma c219 : S 1378070717 1379554417 := k 18562 (by decide +kernel)
private lemma c220 : S 1379554417 1381038839 := k 18572 (by decide +kernel)
private lemma c221 : S 1381038839 1382524183 := k 18582 (by decide +kernel)
private lemma c222 : S 1382524183 1384009937 := k 18592 (by decide +kernel)
private lemma c223 : S 1384009937 1385496829 := k 18602 (by decide +kernel)
private lemma c224 : S 1385496829 1386984589 := k 18612 (by decide +kernel)
private lemma c225 : S 1386984589 1388472779 := k 18622 (by decide +kernel)
private lemma c226 : S 1388472779 1389961919 := k 18632 (by decide +kernel)
private lemma c227 : S 1389961919 1391451821 := k 18642 (by decide +kernel)
private lemma c228 : S 1391451821 1392942689 := k 18652 (by decide +kernel)
private lemma c229 : S 1392942689 1394434199 := k 18662 (by decide +kernel)
private lemma c230 : S 1394434199 1395926381 := k 18672 (by decide +kernel)
private lemma c231 : S 1395926381 1397419241 := k 18682 (by decide +kernel)
private lemma c232 : S 1397419241 1398913333 := k 18692 (by decide +kernel)
private lemma c233 : S 1398913333 1400408069 := k 18702 (by decide +kernel)
private lemma c234 : S 1400408069 1401903311 := k 18712 (by decide +kernel)
private lemma c235 : S 1401903311 1403399689 := k 18720 (by decide +kernel)
private lemma c236 : S 1403399689 1404896663 := k 18730 (by decide +kernel)
private lemma c237 : S 1404896663 1406394359 := k 18740 (by decide +kernel)
private lemma c238 : S 1406394359 1407893101 := k 18750 (by decide +kernel)
private lemma c239 : S 1407893101 1409392433 := k 18760 (by decide +kernel)
private lemma c240 : S 1409392433 1410892603 := k 18770 (by decide +kernel)
private lemma c241 : S 1410892603 1412393849 := k 18780 (by decide +kernel)
private lemma c242 : S 1412393849 1413895631 := k 18790 (by decide +kernel)
private lemma c243 : S 1413895631 1415398367 := k 18800 (by decide +kernel)
private lemma c244 : S 1415398367 1416901793 := k 18810 (by decide +kernel)
private lemma c245 : S 1416901793 1418405887 := k 18820 (by decide +kernel)
private lemma c246 : S 1418405887 1419910573 := k 18830 (by decide +kernel)
private lemma c247 : S 1419910573 1421416739 := k 18840 (by decide +kernel)
private lemma c248 : S 1421416739 1422923423 := k 18850 (by decide +kernel)
private lemma c249 : S 1422923423 1424430919 := k 18860 (by decide +kernel)
private lemma c250 : S 1424430919 1425939343 := k 18870 (by decide +kernel)
private lemma c251 : S 1425939343 1427448349 := k 18880 (by decide +kernel)
private lemma c252 : S 1427448349 1428957931 := k 18890 (by decide +kernel)
private lemma c253 : S 1428957931 1430468623 := k 18900 (by decide +kernel)
private lemma c254 : S 1430468623 1431980003 := k 18910 (by decide +kernel)
private lemma c255 : S 1431980003 1433491981 := k 18920 (by decide +kernel)
private lemma c256 : S 1433491981 1435004819 := k 18930 (by decide +kernel)
private lemma c257 : S 1435004819 1436518667 := k 18940 (by decide +kernel)
private lemma c258 : S 1436518667 1438033099 := k 18950 (by decide +kernel)
private lemma c259 : S 1438033099 1439548639 := k 18960 (by decide +kernel)
private lemma c260 : S 1439548639 1441064929 := k 18970 (by decide +kernel)
private lemma c261 : S 1441064929 1442582093 := k 18980 (by decide +kernel)
private lemma c262 : S 1442582093 1444099913 := k 18990 (by decide +kernel)
private lemma c263 : S 1444099913 1445618737 := k 19000 (by decide +kernel)
private lemma c264 : S 1445618737 1447138111 := k 19010 (by decide +kernel)
private lemma c265 : S 1447138111 1448658571 := k 19020 (by decide +kernel)
private lemma c266 : S 1448658571 1450179337 := k 19030 (by decide +kernel)
private lemma c267 : S 1450179337 1451701283 := k 19040 (by decide +kernel)
private lemma c268 : S 1451701283 1453223663 := k 19050 (by decide +kernel)
private lemma c269 : S 1453223663 1454747207 := k 19060 (by decide +kernel)
private lemma c270 : S 1454747207 1456271213 := k 19070 (by decide +kernel)
private lemma c271 : S 1456271213 1457795929 := k 19080 (by decide +kernel)
private lemma c272 : S 1457795929 1459321909 := k 19090 (by decide +kernel)
private lemma c273 : S 1459321909 1460848561 := k 19100 (by decide +kernel)
private lemma c274 : S 1460848561 1462376009 := k 19110 (by decide +kernel)
private lemma c275 : S 1462376009 1463904109 := k 19120 (by decide +kernel)
private lemma c276 : S 1463904109 1465432957 := k 19130 (by decide +kernel)
private lemma c277 : S 1465432957 1466962619 := k 19140 (by decide +kernel)
private lemma c278 : S 1466962619 1468493227 := k 19150 (by decide +kernel)
private lemma c279 : S 1468493227 1470024817 := k 19160 (by decide +kernel)
private lemma c280 : S 1470024817 1471556837 := k 19170 (by decide +kernel)
private lemma c281 : S 1471556837 1473089803 := k 19180 (by decide +kernel)
private lemma c282 : S 1473089803 1474623529 := k 19190 (by decide +kernel)
private lemma c283 : S 1474623529 1476158273 := k 19200 (by decide +kernel)
private lemma c284 : S 1476158273 1477693621 := k 19210 (by decide +kernel)
private lemma c285 : S 1477693621 1479230017 := k 19220 (by decide +kernel)
private lemma c286 : S 1479230017 1480766993 := k 19230 (by decide +kernel)
private lemma c287 : S 1480766993 1482304771 := k 19240 (by decide +kernel)
private lemma c288 : S 1482304771 1483843393 := k 19250 (by decide +kernel)
private lemma c289 : S 1483843393 1485382733 := k 19260 (by decide +kernel)
private lemma c290 : S 1485382733 1486922939 := k 19270 (by decide +kernel)
private lemma c291 : S 1486922939 1488463981 := k 19280 (by decide +kernel)
private lemma c292 : S 1488463981 1490005747 := k 19290 (by decide +kernel)
private lemma c293 : S 1490005747 1491548647 := k 19300 (by decide +kernel)
private lemma c294 : S 1491548647 1493092049 := k 19310 (by decide +kernel)
private lemma c295 : S 1493092049 1494636089 := k 19320 (by decide +kernel)
private lemma c296 : S 1494636089 1496180989 := k 19330 (by decide +kernel)
private lemma c297 : S 1496180989 1497726749 := k 19340 (by decide +kernel)
private lemma c298 : S 1497726749 1499273393 := k 19350 (by decide +kernel)
private lemma c299 : S 1499273393 1500820781 := k 19360 (by decide +kernel)
private lemma c300 : S 1500820781 1502368853 := k 19370 (by decide +kernel)
private lemma c301 : S 1502368853 1503918037 := k 19380 (by decide +kernel)
private lemma c302 : S 1503918037 1505467993 := k 19390 (by decide +kernel)
private lemma c303 : S 1505467993 1507018607 := k 19400 (by decide +kernel)
private lemma c304 : S 1507018607 1508569939 := k 19410 (by decide +kernel)
private lemma c305 : S 1508569939 1510122091 := k 19420 (by decide +kernel)
private lemma c306 : S 1510122091 1511675251 := k 19430 (by decide +kernel)
private lemma c307 : S 1511675251 1513228987 := k 19440 (by decide +kernel)
private lemma c308 : S 1513228987 1514783639 := k 19450 (by decide +kernel)
private lemma c309 : S 1514783639 1516338973 := k 19460 (by decide +kernel)
private lemma c310 : S 1516338973 1517895593 := k 19470 (by decide +kernel)
private lemma c311 : S 1517895593 1519452317 := k 19480 (by decide +kernel)
private lemma c312 : S 1519452317 1521009967 := k 19490 (by decide +kernel)
private lemma c313 : S 1521009967 1522568423 := k 19500 (by decide +kernel)
private lemma c314 : S 1522568423 1524127699 := k 19510 (by decide +kernel)
private lemma c315 : S 1524127699 1525687951 := k 19520 (by decide +kernel)
private lemma c316 : S 1525687951 1527249071 := k 19530 (by decide +kernel)
private lemma c317 : S 1527249071 1528811257 := k 19540 (by decide +kernel)
private lemma c318 : S 1528811257 1530374033 := k 19550 (by decide +kernel)
private lemma c319 : S 1530374033 1531937369 := k 19560 (by decide +kernel)
private lemma c320 : S 1531937369 1533501461 := k 19570 (by decide +kernel)
private lemma c321 : S 1533501461 1535066447 := k 19580 (by decide +kernel)
private lemma c322 : S 1535066447 1536632137 := k 19590 (by decide +kernel)
private lemma c323 : S 1536632137 1538198699 := k 19600 (by decide +kernel)
private lemma c324 : S 1538198699 1539766093 := k 19610 (by decide +kernel)
private lemma c325 : S 1539766093 1541334491 := k 19620 (by decide +kernel)
private lemma c326 : S 1541334491 1542903587 := k 19630 (by decide +kernel)
private lemma c327 : S 1542903587 1544473241 := k 19640 (by decide +kernel)
private lemma c328 : S 1544473241 1546044023 := k 19650 (by decide +kernel)
private lemma c329 : S 1546044023 1547615359 := k 19660 (by decide +kernel)
private lemma c330 : S 1547615359 1549187347 := k 19670 (by decide +kernel)
private lemma c331 : S 1549187347 1550760371 := k 19680 (by decide +kernel)
private lemma c332 : S 1550760371 1552334237 := k 19690 (by decide +kernel)
private lemma c333 : S 1552334237 1553908567 := k 19700 (by decide +kernel)
private lemma c334 : S 1553908567 1555483981 := k 19710 (by decide +kernel)
private lemma c335 : S 1555483981 1557060221 := k 19720 (by decide +kernel)
private lemma c336 : S 1557060221 1558637207 := k 19730 (by decide +kernel)
private lemma c337 : S 1558637207 1560215101 := k 19740 (by decide +kernel)
private lemma c338 : S 1560215101 1561793447 := k 19750 (by decide +kernel)
private lemma c339 : S 1561793447 1563372689 := k 19760 (by decide +kernel)
private lemma c340 : S 1563372689 1564952899 := k 19770 (by decide +kernel)
private lemma c341 : S 1564952899 1566533747 := k 19780 (by decide +kernel)
private lemma c342 : S 1566533747 1568115371 := k 19790 (by decide +kernel)
private lemma c343 : S 1568115371 1569697433 := k 19800 (by decide +kernel)
private lemma c344 : S 1569697433 1571280551 := k 19810 (by decide +kernel)
private lemma c345 : S 1571280551 1572864607 := k 19820 (by decide +kernel)
private lemma c346 : S 1572864607 1574449631 := k 19830 (by decide +kernel)
private lemma c347 : S 1574449631 1576035379 := k 19840 (by decide +kernel)
private lemma c348 : S 1576035379 1577621971 := k 19850 (by decide +kernel)
private lemma c349 : S 1577621971 1579209641 := k 19860 (by decide +kernel)
private lemma c350 : S 1579209641 1580797901 := k 19870 (by decide +kernel)
private lemma c351 : S 1580797901 1582387129 := k 19880 (by decide +kernel)
private lemma c352 : S 1582387129 1583977019 := k 19890 (by decide +kernel)
private lemma c353 : S 1583977019 1585567609 := k 19900 (by decide +kernel)
private lemma c354 : S 1585567609 1587159089 := k 19910 (by decide +kernel)
private lemma c355 : S 1587159089 1588751287 := k 19920 (by decide +kernel)
private lemma c356 : S 1588751287 1590344111 := k 19930 (by decide +kernel)
private lemma c357 : S 1590344111 1591938079 := k 19940 (by decide +kernel)
private lemma c358 : S 1591938079 1593532823 := k 19950 (by decide +kernel)
private lemma c359 : S 1593532823 1595128111 := k 19960 (by decide +kernel)
private lemma c360 : S 1595128111 1596724321 := k 19970 (by decide +kernel)
private lemma c361 : S 1596724321 1598321117 := k 19980 (by decide +kernel)
private lemma c362 : S 1598321117 1599919157 := k 19990 (by decide +kernel)
private lemma c363 : S 1599919157 1601517569 := k 20000 (by decide +kernel)
private lemma c364 : S 1601517569 1603117213 := k 20010 (by decide +kernel)
private lemma c365 : S 1603117213 1604717651 := k 20020 (by decide +kernel)
private lemma c366 : S 1604717651 1606318411 := k 20030 (by decide +kernel)
private lemma c367 : S 1606318411 1607920357 := k 20040 (by decide +kernel)
private lemma c368 : S 1607920357 1609522807 := k 20050 (by decide +kernel)
private lemma c369 : S 1609522807 1611126323 := k 20060 (by decide +kernel)
private lemma c370 : S 1611126323 1612730699 := k 20070 (by decide +kernel)
private lemma c371 : S 1612730699 1614335603 := k 20080 (by decide +kernel)
private lemma c372 : S 1614335603 1615941541 := k 20090 (by decide +kernel)
private lemma c373 : S 1615941541 1617548377 := k 20100 (by decide +kernel)
private lemma c374 : S 1617548377 1619155717 := k 20110 (by decide +kernel)
private lemma c375 : S 1619155717 1620763877 := k 20120 (by decide +kernel)
private lemma c376 : S 1620763877 1622372959 := k 20130 (by decide +kernel)
private lemma c377 : S 1622372959 1623982673 := k 20140 (by decide +kernel)
private lemma c378 : S 1623982673 1625593247 := k 20150 (by decide +kernel)
private lemma c379 : S 1625593247 1627204571 := k 20160 (by decide +kernel)
private lemma c380 : S 1627204571 1628816759 := k 20170 (by decide +kernel)
private lemma c381 : S 1628816759 1630429763 := k 20180 (by decide +kernel)
private lemma c382 : S 1630429763 1632043603 := k 20190 (by decide +kernel)
private lemma c383 : S 1632043603 1633658359 := k 20200 (by decide +kernel)
private lemma c384 : S 1633658359 1635274057 := k 20210 (by decide +kernel)
private lemma c385 : S 1635274057 1636890163 := k 20220 (by decide +kernel)
private lemma c386 : S 1636890163 1638507487 := k 20230 (by decide +kernel)
private lemma c387 : S 1638507487 1640125579 := k 20240 (by decide +kernel)
private lemma c388 : S 1640125579 1641744073 := k 20250 (by decide +kernel)
private lemma c389 : S 1641744073 1643363263 := k 20260 (by decide +kernel)
private lemma c390 : S 1643363263 1644983497 := k 20270 (by decide +kernel)
private lemma c391 : S 1644983497 1646604667 := k 20280 (by decide +kernel)
private lemma c392 : S 1646604667 1648226539 := k 20290 (by decide +kernel)
private lemma c393 : S 1648226539 1649849459 := k 20300 (by decide +kernel)
private lemma c394 : S 1649849459 1651472909 := k 20310 (by decide +kernel)
private lemma c395 : S 1651472909 1653097157 := k 20320 (by decide +kernel)
private lemma c396 : S 1653097157 1654722079 := k 20330 (by decide +kernel)
private lemma c397 : S 1654722079 1656347779 := k 20340 (by decide +kernel)
private lemma c398 : S 1656347779 1657974233 := k 20350 (by decide +kernel)
private lemma c399 : S 1657974233 1659601381 := k 20360 (by decide +kernel)
private lemma c400 : S 1659601381 1661229599 := k 20370 (by decide +kernel)
private lemma c401 : S 1661229599 1662858671 := k 20380 (by decide +kernel)
private lemma c402 : S 1662858671 1664488537 := k 20390 (by decide +kernel)
private lemma c403 : S 1664488537 1666119097 := k 20400 (by decide +kernel)
private lemma c404 : S 1666119097 1667750527 := k 20410 (by decide +kernel)
private lemma c405 : S 1667750527 1669382777 := k 20420 (by decide +kernel)
private lemma c406 : S 1669382777 1671015919 := k 20430 (by decide +kernel)
private lemma c407 : S 1671015919 1672649413 := k 20440 (by decide +kernel)
private lemma c408 : S 1672649413 1674283901 := k 20450 (by decide +kernel)
private lemma c409 : S 1674283901 1675919569 := k 20460 (by decide +kernel)
private lemma c410 : S 1675919569 1677555697 := k 20468 (by decide +kernel)
private lemma c411 : S 1677555697 1679192381 := k 20478 (by decide +kernel)
private lemma c412 : S 1679192381 1680830057 := k 20488 (by decide +kernel)
private lemma c413 : S 1680830057 1682468537 := k 20498 (by decide +kernel)
private lemma c414 : S 1682468537 1684107739 := k 20508 (by decide +kernel)
private lemma c415 : S 1684107739 1685747593 := k 20518 (by decide +kernel)
private lemma c416 : S 1685747593 1687388243 := k 20528 (by decide +kernel)
private lemma c417 : S 1687388243 1689030073 := k 20538 (by decide +kernel)
private lemma c418 : S 1689030073 1690672261 := k 20548 (by decide +kernel)
private lemma c419 : S 1690672261 1692315571 := k 20558 (by decide +kernel)
private lemma c420 : S 1692315571 1693959581 := k 20568 (by decide +kernel)
private lemma c421 : S 1693959581 1695604397 := k 20578 (by decide +kernel)
private lemma c422 : S 1695604397 1697249839 := k 20588 (by decide +kernel)
private lemma c423 : S 1697249839 1698896021 := k 20598 (by decide +kernel)
private lemma c424 : S 1698896021 1700543191 := k 20608 (by decide +kernel)
private lemma c425 : S 1700543191 1702190723 := k 20618 (by decide +kernel)
private lemma c426 : S 1702190723 1703839889 := k 20628 (by decide +kernel)
private lemma c427 : S 1703839889 1705489603 := k 20638 (by decide +kernel)
private lemma c428 : S 1705489603 1707139799 := k 20648 (by decide +kernel)
private lemma c429 : S 1707139799 1708791247 := k 20658 (by decide +kernel)
private lemma c430 : S 1708791247 1710443353 := k 20668 (by decide +kernel)
private lemma c431 : S 1710443353 1712096219 := k 20678 (by decide +kernel)
private lemma c432 : S 1712096219 1713749927 := k 20688 (by decide +kernel)
private lemma c433 : S 1713749927 1715404277 := k 20698 (by decide +kernel)
private lemma c434 : S 1715404277 1717059199 := k 20708 (by decide +kernel)
private lemma c435 : S 1717059199 1718715377 := k 20718 (by decide +kernel)
private lemma c436 : S 1718715377 1720372057 := k 20728 (by decide +kernel)
private lemma c437 : S 1720372057 1722029609 := k 20738 (by decide +kernel)
private lemma c438 : S 1722029609 1723688237 := k 20748 (by decide +kernel)
private lemma c439 : S 1723688237 1725347137 := k 20758 (by decide +kernel)
private lemma c440 : S 1725347137 1727006923 := k 20768 (by decide +kernel)
private lemma c441 : S 1727006923 1728667903 := k 20778 (by decide +kernel)
private lemma c442 : S 1728667903 1730329453 := k 20788 (by decide +kernel)
private lemma c443 : S 1730329453 1731991777 := k 20798 (by decide +kernel)
private lemma c444 : S 1731991777 1733654789 := k 20808 (by decide +kernel)
private lemma c445 : S 1733654789 1735318499 := k 20818 (by decide +kernel)
private lemma c446 : S 1735318499 1736983453 := k 20828 (by decide +kernel)
private lemma c447 : S 1736983453 1738648819 := k 20838 (by decide +kernel)
private lemma c448 : S 1738648819 1740314981 := k 20848 (by decide +kernel)
private lemma c449 : S 1740314981 1741982113 := k 20858 (by decide +kernel)
private lemma c450 : S 1741982113 1743650221 := k 20868 (by decide +kernel)
private lemma c451 : S 1743650221 1745319211 := k 20878 (by decide +kernel)
private lemma c452 : S 1745319211 1746989089 := k 20888 (by decide +kernel)
private lemma c453 : S 1746989089 1748659477 := k 20898 (by decide +kernel)
private lemma c454 : S 1748659477 1750330667 := k 20908 (by decide +kernel)
private lemma c455 : S 1750330667 1752002311 := k 20918 (by decide +kernel)
private lemma c456 : S 1752002311 1753675097 := k 20928 (by decide +kernel)
private lemma c457 : S 1753675097 1755348449 := k 20938 (by decide +kernel)
private lemma c458 : S 1755348449 1757022829 := k 20948 (by decide +kernel)
private lemma c459 : S 1757022829 1758698251 := k 20958 (by decide +kernel)
private lemma c460 : S 1758698251 1760373829 := k 20968 (by decide +kernel)
private lemma c461 : S 1760373829 1762050659 := k 20978 (by decide +kernel)
private lemma c462 : S 1762050659 1763728163 := k 20988 (by decide +kernel)
private lemma c463 : S 1763728163 1765406479 := k 20998 (by decide +kernel)
private lemma c464 : S 1765406479 1767085501 := k 21008 (by decide +kernel)
private lemma c465 : S 1767085501 1768765393 := k 21018 (by decide +kernel)
private lemma c466 : S 1768765393 1770446039 := k 21028 (by decide +kernel)
private lemma c467 : S 1770446039 1772127677 := k 21038 (by decide +kernel)
private lemma c468 : S 1772127677 1773810637 := k 21048 (by decide +kernel)
private lemma c469 : S 1773810637 1775493773 := k 21058 (by decide +kernel)
private lemma c470 : S 1775493773 1777177679 := k 21068 (by decide +kernel)
private lemma c471 : S 1777177679 1778862539 := k 21078 (by decide +kernel)
private lemma c472 : S 1778862539 1780548359 := k 21088 (by decide +kernel)
private lemma c473 : S 1780548359 1782234989 := k 21098 (by decide +kernel)
private lemma c474 : S 1782234989 1783921757 := k 21108 (by decide +kernel)
private lemma c475 : S 1783921757 1785609673 := k 21118 (by decide +kernel)
private lemma c476 : S 1785609673 1787298529 := k 21128 (by decide +kernel)
private lemma c477 : S 1787298529 1788988433 := k 21138 (by decide +kernel)
private lemma c478 : S 1788988433 1790679067 := k 21148 (by decide +kernel)
private lemma c479 : S 1790679067 1792370191 := k 21158 (by decide +kernel)
private lemma c480 : S 1792370191 1794062191 := k 21168 (by decide +kernel)
private lemma c481 : S 1794062191 1795754773 := k 21178 (by decide +kernel)
private lemma c482 : S 1795754773 1797448363 := k 21188 (by decide +kernel)
private lemma c483 : S 1797448363 1799142679 := k 21198 (by decide +kernel)
private lemma c484 : S 1799142679 1800837497 := k 21208 (by decide +kernel)
private lemma c485 : S 1800837497 1802533723 := k 21218 (by decide +kernel)
private lemma c486 : S 1802533723 1804230499 := k 21228 (by decide +kernel)
private lemma c487 : S 1804230499 1805928151 := k 21238 (by decide +kernel)
private lemma c488 : S 1805928151 1807626169 := k 21248 (by decide +kernel)
private lemma c489 : S 1807626169 1809325033 := k 21258 (by decide +kernel)
private lemma c490 : S 1809325033 1811024923 := k 21268 (by decide +kernel)
private lemma c491 : S 1811024923 1812725753 := k 21278 (by decide +kernel)
private lemma c492 : S 1812725753 1814427403 := k 21288 (by decide +kernel)
private lemma c493 : S 1814427403 1816129981 := k 21298 (by decide +kernel)
private lemma c494 : S 1816129981 1817833033 := k 21308 (by decide +kernel)
private lemma c495 : S 1817833033 1819537037 := k 21318 (by decide +kernel)
private lemma c496 : S 1819537037 1821241997 := k 21328 (by decide +kernel)
private lemma c497 : S 1821241997 1822947521 := k 21338 (by decide +kernel)
private lemma c498 : S 1822947521 1824653783 := k 21348 (by decide +kernel)
private lemma c499 : S 1824653783 1826360791 := k 21358 (by decide +kernel)
private lemma c500 : S 1826360791 1828068581 := k 21368 (by decide +kernel)
private lemma c501 : S 1828068581 1829777297 := k 21378 (by decide +kernel)
private lemma c502 : S 1829777297 1831486777 := k 21388 (by decide +kernel)
private lemma c503 : S 1831486777 1833197263 := k 21398 (by decide +kernel)
private lemma c504 : S 1833197263 1834908533 := k 21408 (by decide +kernel)
private lemma c505 : S 1834908533 1836620521 := k 21418 (by decide +kernel)
private lemma c506 : S 1836620521 1838333557 := k 21428 (by decide +kernel)
private lemma c507 : S 1838333557 1840047073 := k 21438 (by decide +kernel)
private lemma c508 : S 1840047073 1841761211 := k 21448 (by decide +kernel)
private lemma c509 : S 1841761211 1843476527 := k 21458 (by decide +kernel)
private lemma c510 : S 1843476527 1845192623 := k 21468 (by decide +kernel)
private lemma c511 : S 1845192623 1846909423 := k 21478 (by decide +kernel)
private lemma c512 : S 1846909423 1848627103 := k 21488 (by decide +kernel)
private lemma c513 : S 1848627103 1850345611 := k 21498 (by decide +kernel)
private lemma c514 : S 1850345611 1852064519 := k 21508 (by decide +kernel)
private lemma c515 : S 1852064519 1853784391 := k 21518 (by decide +kernel)
private lemma c516 : S 1853784391 1855505383 := k 21528 (by decide +kernel)
private lemma c517 : S 1855505383 1857226907 := k 21538 (by decide +kernel)
private lemma c518 : S 1857226907 1858949377 := k 21548 (by decide +kernel)
private lemma c519 : S 1858949377 1860672713 := k 21558 (by decide +kernel)
private lemma c520 : S 1860672713 1862396719 := k 21568 (by decide +kernel)
private lemma c521 : S 1862396719 1864121669 := k 21578 (by decide +kernel)
private lemma c522 : S 1864121669 1865847317 := k 21588 (by decide +kernel)
private lemma c523 : S 1865847317 1867573699 := k 21598 (by decide +kernel)
private lemma c524 : S 1867573699 1869301067 := k 21608 (by decide +kernel)
private lemma c525 : S 1869301067 1871029169 := k 21618 (by decide +kernel)
private lemma c526 : S 1871029169 1872757921 := k 21628 (by decide +kernel)
private lemma c527 : S 1872757921 1874487553 := k 21638 (by decide +kernel)
private lemma c528 : S 1874487553 1876218037 := k 21648 (by decide +kernel)
private lemma c529 : S 1876218037 1877949349 := k 21658 (by decide +kernel)
private lemma c530 : S 1877949349 1879681439 := k 21668 (by decide +kernel)
private lemma c531 : S 1879681439 1881414323 := k 21678 (by decide +kernel)
private lemma c532 : S 1881414323 1883148097 := k 21688 (by decide +kernel)
private lemma c533 : S 1883148097 1884882581 := k 21698 (by decide +kernel)
private lemma c534 : S 1884882581 1886617549 := k 21708 (by decide +kernel)
private lemma c535 : S 1886617549 1888353433 := k 21718 (by decide +kernel)
private lemma c536 : S 1888353433 1890090199 := k 21728 (by decide +kernel)
private lemma c537 : S 1890090199 1891827571 := k 21738 (by decide +kernel)
private lemma c538 : S 1891827571 1893565769 := k 21748 (by decide +kernel)
private lemma c539 : S 1893565769 1895304667 := k 21758 (by decide +kernel)
private lemma c540 : S 1895304667 1897044521 := k 21768 (by decide +kernel)
private lemma c541 : S 1897044521 1898785181 := k 21778 (by decide +kernel)
private lemma c542 : S 1898785181 1900526807 := k 21788 (by decide +kernel)
private lemma c543 : S 1900526807 1902269183 := k 21798 (by decide +kernel)
private lemma c544 : S 1902269183 1904012251 := k 21808 (by decide +kernel)
private lemma c545 : S 1904012251 1905755989 := k 21818 (by decide +kernel)
private lemma c546 : S 1905755989 1907500811 := k 21828 (by decide +kernel)
private lemma c547 : S 1907500811 1909246343 := k 21838 (by decide +kernel)
private lemma c548 : S 1909246343 1910992609 := k 21848 (by decide +kernel)
private lemma c549 : S 1910992609 1912739713 := k 21858 (by decide +kernel)
private lemma c550 : S 1912739713 1914487621 := k 21868 (by decide +kernel)
private lemma c551 : S 1914487621 1916236541 := k 21878 (by decide +kernel)
private lemma c552 : S 1916236541 1917986221 := k 21888 (by decide +kernel)
private lemma c553 : S 1917986221 1919736281 := k 21898 (by decide +kernel)
private lemma c554 : S 1919736281 1921487429 := k 21908 (by decide +kernel)
private lemma c555 : S 1921487429 1923239471 := k 21918 (by decide +kernel)
private lemma c556 : S 1923239471 1924992299 := k 21928 (by decide +kernel)
private lemma c557 : S 1924992299 1926745921 := k 21938 (by decide +kernel)
private lemma c558 : S 1926745921 1928500397 := k 21948 (by decide +kernel)
private lemma c559 : S 1928500397 1930255589 := k 21958 (by decide +kernel)
private lemma c560 : S 1930255589 1932011659 := k 21968 (by decide +kernel)
private lemma c561 : S 1932011659 1933768147 := k 21978 (by decide +kernel)
private lemma c562 : S 1933768147 1935525901 := k 21988 (by decide +kernel)
private lemma c563 : S 1935525901 1937284483 := k 21998 (by decide +kernel)
private lemma c564 : S 1937284483 1939043839 := k 22008 (by decide +kernel)
private lemma c565 : S 1939043839 1940803903 := k 22018 (by decide +kernel)
private lemma c566 : S 1940803903 1942564669 := k 22028 (by decide +kernel)
private lemma c567 : S 1942564669 1944326707 := k 22038 (by decide +kernel)
private lemma c568 : S 1944326707 1946089177 := k 22048 (by decide +kernel)
private lemma c569 : S 1946089177 1947852173 := k 22058 (by decide +kernel)
private lemma c570 : S 1947852173 1949616421 := k 22068 (by decide +kernel)
private lemma c571 : S 1949616421 1951381489 := k 22078 (by decide +kernel)
private lemma c572 : S 1951381489 1953147019 := k 22088 (by decide +kernel)
private lemma c573 : S 1953147019 1954913431 := k 22098 (by decide +kernel)
private lemma c574 : S 1954913431 1956680573 := k 22108 (by decide +kernel)
private lemma c575 : S 1956680573 1958448623 := k 22118 (by decide +kernel)
private lemma c576 : S 1958448623 1960217197 := k 22128 (by decide +kernel)
private lemma c577 : S 1960217197 1961987047 := k 22138 (by decide +kernel)
private lemma c578 : S 1961987047 1963757233 := k 22148 (by decide +kernel)
private lemma c579 : S 1963757233 1965528469 := k 22158 (by decide +kernel)
private lemma c580 : S 1965528469 1967300399 := k 22168 (by decide +kernel)
private lemma c581 : S 1967300399 1969073387 := k 22178 (by decide +kernel)
private lemma c582 : S 1969073387 1970847169 := k 22188 (by decide +kernel)
private lemma c583 : S 1970847169 1972621837 := k 22198 (by decide +kernel)
private lemma c584 : S 1972621837 1974396953 := k 22208 (by decide +kernel)
private lemma c585 : S 1974396953 1976172931 := k 22218 (by decide +kernel)
private lemma c586 : S 1976172931 1977949537 := k 22228 (by decide +kernel)
private lemma c587 : S 1977949537 1979727157 := k 22238 (by decide +kernel)
private lemma c588 : S 1979727157 1981505767 := k 22248 (by decide +kernel)
private lemma c589 : S 1981505767 1983285107 := k 22258 (by decide +kernel)
private lemma c590 : S 1983285107 1985064967 := k 22268 (by decide +kernel)
private lemma c591 : S 1985064967 1986845807 := k 22278 (by decide +kernel)
private lemma c592 : S 1986845807 1988627287 := k 22288 (by decide +kernel)
private lemma c593 : S 1988627287 1990409689 := k 22298 (by decide +kernel)
private lemma c594 : S 1990409689 1992193123 := k 22308 (by decide +kernel)
private lemma c595 : S 1992193123 1993976819 := k 22316 (by decide +kernel)
private lemma c596 : S 1993976819 1995761401 := k 22326 (by decide +kernel)
private lemma c597 : S 1995761401 1997547037 := k 22336 (by decide +kernel)
private lemma c598 : S 1997547037 1999333459 := k 22346 (by decide +kernel)
private lemma c599 : S 1999333459 2001120391 := k 22356 (by decide +kernel)
private lemma c600 : S 2001120391 2002908181 := k 22366 (by decide +kernel)
private lemma c601 : S 2002908181 2004696487 := k 22376 (by decide +kernel)
private lemma c602 : S 2004696487 2006485693 := k 22386 (by decide +kernel)
private lemma c603 : S 2006485693 2008275743 := k 22396 (by decide +kernel)
private lemma c604 : S 2008275743 2010066913 := k 22406 (by decide +kernel)
private lemma c605 : S 2010066913 2011858517 := k 22416 (by decide +kernel)
private lemma c606 : S 2011858517 2013650993 := k 22426 (by decide +kernel)
private lemma c607 : S 2013650993 2015444047 := k 22436 (by decide +kernel)
private lemma c608 : S 2015444047 2017238501 := k 22446 (by decide +kernel)
private lemma c609 : S 2017238501 2019033617 := k 22456 (by decide +kernel)
private lemma c610 : S 2019033617 2020829579 := k 22466 (by decide +kernel)
private lemma c611 : S 2020829579 2022626477 := k 22476 (by decide +kernel)
private lemma c612 : S 2022626477 2024424037 := k 22486 (by decide +kernel)
private lemma c613 : S 2024424037 2026222343 := k 22496 (by decide +kernel)
private lemma c614 : S 2026222343 2028021227 := k 22506 (by decide +kernel)
private lemma c615 : S 2028021227 2029820941 := k 22516 (by decide +kernel)
private lemma c616 : S 2029820941 2031621677 := k 22526 (by decide +kernel)
private lemma c617 : S 2031621677 2033423137 := k 22536 (by decide +kernel)
private lemma c618 : S 2033423137 2035225501 := k 22546 (by decide +kernel)
private lemma c619 : S 2035225501 2037028559 := k 22556 (by decide +kernel)
private lemma c620 : S 2037028559 2038832429 := k 22566 (by decide +kernel)
private lemma c621 : S 2038832429 2040637367 := k 22576 (by decide +kernel)
private lemma c622 : S 2040637367 2042442697 := k 22586 (by decide +kernel)
private lemma c623 : S 2042442697 2044248887 := k 22596 (by decide +kernel)
private lemma c624 : S 2044248887 2046055897 := k 22606 (by decide +kernel)
private lemma c625 : S 2046055897 2047863413 := k 22616 (by decide +kernel)
private lemma c626 : S 2047863413 2049672227 := k 22626 (by decide +kernel)
private lemma c627 : S 2049672227 2051481787 := k 22636 (by decide +kernel)
private lemma c628 : S 2051481787 2053291957 := k 22646 (by decide +kernel)
private lemma c629 : S 2053291957 2055102869 := k 22656 (by decide +kernel)
private lemma c630 : S 2055102869 2056914287 := k 22666 (by decide +kernel)
private lemma c631 : S 2056914287 2058726997 := k 22676 (by decide +kernel)
private lemma c632 : S 2058726997 2060540627 := k 22686 (by decide +kernel)
private lemma c633 : S 2060540627 2062354843 := k 22696 (by decide +kernel)
private lemma c634 : S 2062354843 2064169889 := k 22706 (by decide +kernel)
private lemma c635 : S 2064169889 2065985657 := k 22716 (by decide +kernel)
private lemma c636 : S 2065985657 2067802337 := k 22726 (by decide +kernel)
private lemma c637 : S 2067802337 2069619527 := k 22736 (by decide +kernel)
private lemma c638 : S 2069619527 2071437821 := k 22746 (by decide +kernel)
private lemma c639 : S 2071437821 2073256847 := k 22756 (by decide +kernel)
private lemma c640 : S 2073256847 2075076823 := k 22766 (by decide +kernel)
private lemma c641 : S 2075076823 2076897839 := k 22776 (by decide +kernel)
private lemma c642 : S 2076897839 2078719261 := k 22786 (by decide +kernel)
private lemma c643 : S 2078719261 2080541509 := k 22796 (by decide +kernel)
private lemma c644 : S 2080541509 2082364651 := k 22806 (by decide +kernel)
private lemma c645 : S 2082364651 2084188441 := k 22816 (by decide +kernel)
private lemma c646 : S 2084188441 2086013233 := k 22826 (by decide +kernel)
private lemma c647 : S 2086013233 2087838481 := k 22836 (by decide +kernel)
private lemma c648 : S 2087838481 2089664597 := k 22846 (by decide +kernel)
private lemma c649 : S 2089664597 2091491473 := k 22856 (by decide +kernel)
private lemma c650 : S 2091491473 2093319551 := k 22866 (by decide +kernel)
private lemma c651 : S 2093319551 2095148023 := k 22876 (by decide +kernel)
private lemma c652 : S 2095148023 2096977583 := k 22886 (by decide +kernel)
private lemma c653 : S 2096977583 2098807901 := k 22896 (by decide +kernel)
private lemma c654 : S 2098807901 2100639011 := k 22906 (by decide +kernel)
private lemma c655 : S 2100639011 2102470831 := k 22916 (by decide +kernel)
private lemma c656 : S 2102470831 2104303283 := k 22926 (by decide +kernel)
private lemma c657 : S 2104303283 2106136771 := k 22936 (by decide +kernel)
private lemma c658 : S 2106136771 2107970989 := k 22946 (by decide +kernel)
private lemma c659 : S 2107970989 2109806269 := k 22956 (by decide +kernel)
private lemma c660 : S 2109806269 2111641957 := k 22966 (by decide +kernel)
private lemma c661 : S 2111641957 2113478359 := k 22976 (by decide +kernel)
private lemma c662 : S 2113478359 2115315677 := k 22986 (by decide +kernel)
private lemma c663 : S 2115315677 2117153839 := k 22996 (by decide +kernel)
private lemma c664 : S 2117153839 2118992891 := k 23006 (by decide +kernel)
private lemma c665 : S 2118992891 2120832919 := k 23016 (by decide +kernel)
private lemma c666 : S 2120832919 2122673741 := k 23026 (by decide +kernel)
private lemma c667 : S 2122673741 2124514981 := k 23036 (by decide +kernel)
private lemma c668 : S 2124514981 2126357237 := k 23046 (by decide +kernel)
private lemma c669 : S 2126357237 2128199981 := k 23056 (by decide +kernel)
private lemma c670 : S 2128199981 2130043819 := k 23066 (by decide +kernel)
private lemma c671 : S 2130043819 2131888547 := k 23076 (by decide +kernel)
private lemma c672 : S 2131888547 2133733781 := k 23086 (by decide +kernel)
private lemma c673 : S 2133733781 2135579891 := k 23096 (by decide +kernel)
private lemma c674 : S 2135579891 2137427093 := k 23106 (by decide +kernel)
private lemma c675 : S 2137427093 2139274997 := k 23116 (by decide +kernel)
private lemma c676 : S 2139274997 2141123609 := k 23126 (by decide +kernel)
private lemma c677 : S 2141123609 2142972959 := k 23136 (by decide +kernel)
private lemma c678 : S 2142972959 2144823223 := k 23146 (by decide +kernel)
private lemma c679 : S 2144823223 2146674259 := k 23156 (by decide +kernel)
private lemma c680 : S 2146674259 2148526109 := k 23166 (by decide +kernel)

private lemma band : S 1073741823 2148526109 :=
  (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c1 c2) c3) (mrg (mrg c4 c5) c6)) (mrg (mrg (mrg c7 c8) c9) (mrg c10 c11))) (mrg (mrg (mrg (mrg c12 c13) c14) (mrg (mrg c15 c16) c17)) (mrg (mrg (mrg c18 c19) c20) (mrg c21 c22)))) (mrg (mrg (mrg (mrg (mrg c23 c24) c25) (mrg (mrg c26 c27) c28)) (mrg (mrg (mrg c29 c30) c31) (mrg c32 c33))) (mrg (mrg (mrg (mrg c34 c35) c36) (mrg c37 c38)) (mrg (mrg (mrg c39 c40) c41) (mrg c42 c43))))) (mrg (mrg (mrg (mrg (mrg (mrg c44 c45) c46) (mrg (mrg c47 c48) c49)) (mrg (mrg (mrg c50 c51) c52) (mrg c53 c54))) (mrg (mrg (mrg (mrg c55 c56) c57) (mrg c58 c59)) (mrg (mrg (mrg c60 c61) c62) (mrg c63 c64)))) (mrg (mrg (mrg (mrg (mrg c65 c66) c67) (mrg (mrg c68 c69) c70)) (mrg (mrg (mrg c71 c72) c73) (mrg c74 c75))) (mrg (mrg (mrg (mrg c76 c77) c78) (mrg c79 c80)) (mrg (mrg (mrg c81 c82) c83) (mrg c84 c85)))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c86 c87) c88) (mrg (mrg c89 c90) c91)) (mrg (mrg (mrg c92 c93) c94) (mrg c95 c96))) (mrg (mrg (mrg (mrg c97 c98) c99) (mrg (mrg c100 c101) c102)) (mrg (mrg (mrg c103 c104) c105) (mrg c106 c107)))) (mrg (mrg (mrg (mrg (mrg c108 c109) c110) (mrg (mrg c111 c112) c113)) (mrg (mrg (mrg c114 c115) c116) (mrg c117 c118))) (mrg (mrg (mrg (mrg c119 c120) c121) (mrg c122 c123)) (mrg (mrg (mrg c124 c125) c126) (mrg c127 c128))))) (mrg (mrg (mrg (mrg (mrg (mrg c129 c130) c131) (mrg (mrg c132 c133) c134)) (mrg (mrg (mrg c135 c136) c137) (mrg c138 c139))) (mrg (mrg (mrg (mrg c140 c141) c142) (mrg c143 c144)) (mrg (mrg (mrg c145 c146) c147) (mrg c148 c149)))) (mrg (mrg (mrg (mrg (mrg c150 c151) c152) (mrg (mrg c153 c154) c155)) (mrg (mrg (mrg c156 c157) c158) (mrg c159 c160))) (mrg (mrg (mrg (mrg c161 c162) c163) (mrg c164 c165)) (mrg (mrg (mrg c166 c167) c168) (mrg c169 c170))))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c171 c172) c173) (mrg (mrg c174 c175) c176)) (mrg (mrg (mrg c177 c178) c179) (mrg c180 c181))) (mrg (mrg (mrg (mrg c182 c183) c184) (mrg (mrg c185 c186) c187)) (mrg (mrg (mrg c188 c189) c190) (mrg c191 c192)))) (mrg (mrg (mrg (mrg (mrg c193 c194) c195) (mrg (mrg c196 c197) c198)) (mrg (mrg (mrg c199 c200) c201) (mrg c202 c203))) (mrg (mrg (mrg (mrg c204 c205) c206) (mrg c207 c208)) (mrg (mrg (mrg c209 c210) c211) (mrg c212 c213))))) (mrg (mrg (mrg (mrg (mrg (mrg c214 c215) c216) (mrg (mrg c217 c218) c219)) (mrg (mrg (mrg c220 c221) c222) (mrg c223 c224))) (mrg (mrg (mrg (mrg c225 c226) c227) (mrg c228 c229)) (mrg (mrg (mrg c230 c231) c232) (mrg c233 c234)))) (mrg (mrg (mrg (mrg (mrg c235 c236) c237) (mrg (mrg c238 c239) c240)) (mrg (mrg (mrg c241 c242) c243) (mrg c244 c245))) (mrg (mrg (mrg (mrg c246 c247) c248) (mrg c249 c250)) (mrg (mrg (mrg c251 c252) c253) (mrg c254 c255)))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c256 c257) c258) (mrg (mrg c259 c260) c261)) (mrg (mrg (mrg c262 c263) c264) (mrg c265 c266))) (mrg (mrg (mrg (mrg c267 c268) c269) (mrg (mrg c270 c271) c272)) (mrg (mrg (mrg c273 c274) c275) (mrg c276 c277)))) (mrg (mrg (mrg (mrg (mrg c278 c279) c280) (mrg (mrg c281 c282) c283)) (mrg (mrg (mrg c284 c285) c286) (mrg c287 c288))) (mrg (mrg (mrg (mrg c289 c290) c291) (mrg c292 c293)) (mrg (mrg (mrg c294 c295) c296) (mrg c297 c298))))) (mrg (mrg (mrg (mrg (mrg (mrg c299 c300) c301) (mrg (mrg c302 c303) c304)) (mrg (mrg (mrg c305 c306) c307) (mrg c308 c309))) (mrg (mrg (mrg (mrg c310 c311) c312) (mrg c313 c314)) (mrg (mrg (mrg c315 c316) c317) (mrg c318 c319)))) (mrg (mrg (mrg (mrg (mrg c320 c321) c322) (mrg (mrg c323 c324) c325)) (mrg (mrg (mrg c326 c327) c328) (mrg c329 c330))) (mrg (mrg (mrg (mrg c331 c332) c333) (mrg c334 c335)) (mrg (mrg (mrg c336 c337) c338) (mrg c339 c340)))))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c341 c342) c343) (mrg (mrg c344 c345) c346)) (mrg (mrg (mrg c347 c348) c349) (mrg c350 c351))) (mrg (mrg (mrg (mrg c352 c353) c354) (mrg (mrg c355 c356) c357)) (mrg (mrg (mrg c358 c359) c360) (mrg c361 c362)))) (mrg (mrg (mrg (mrg (mrg c363 c364) c365) (mrg (mrg c366 c367) c368)) (mrg (mrg (mrg c369 c370) c371) (mrg c372 c373))) (mrg (mrg (mrg (mrg c374 c375) c376) (mrg c377 c378)) (mrg (mrg (mrg c379 c380) c381) (mrg c382 c383))))) (mrg (mrg (mrg (mrg (mrg (mrg c384 c385) c386) (mrg (mrg c387 c388) c389)) (mrg (mrg (mrg c390 c391) c392) (mrg c393 c394))) (mrg (mrg (mrg (mrg c395 c396) c397) (mrg c398 c399)) (mrg (mrg (mrg c400 c401) c402) (mrg c403 c404)))) (mrg (mrg (mrg (mrg (mrg c405 c406) c407) (mrg (mrg c408 c409) c410)) (mrg (mrg (mrg c411 c412) c413) (mrg c414 c415))) (mrg (mrg (mrg (mrg c416 c417) c418) (mrg c419 c420)) (mrg (mrg (mrg c421 c422) c423) (mrg c424 c425)))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c426 c427) c428) (mrg (mrg c429 c430) c431)) (mrg (mrg (mrg c432 c433) c434) (mrg c435 c436))) (mrg (mrg (mrg (mrg c437 c438) c439) (mrg (mrg c440 c441) c442)) (mrg (mrg (mrg c443 c444) c445) (mrg c446 c447)))) (mrg (mrg (mrg (mrg (mrg c448 c449) c450) (mrg (mrg c451 c452) c453)) (mrg (mrg (mrg c454 c455) c456) (mrg c457 c458))) (mrg (mrg (mrg (mrg c459 c460) c461) (mrg c462 c463)) (mrg (mrg (mrg c464 c465) c466) (mrg c467 c468))))) (mrg (mrg (mrg (mrg (mrg (mrg c469 c470) c471) (mrg (mrg c472 c473) c474)) (mrg (mrg (mrg c475 c476) c477) (mrg c478 c479))) (mrg (mrg (mrg (mrg c480 c481) c482) (mrg c483 c484)) (mrg (mrg (mrg c485 c486) c487) (mrg c488 c489)))) (mrg (mrg (mrg (mrg (mrg c490 c491) c492) (mrg (mrg c493 c494) c495)) (mrg (mrg (mrg c496 c497) c498) (mrg c499 c500))) (mrg (mrg (mrg (mrg c501 c502) c503) (mrg c504 c505)) (mrg (mrg (mrg c506 c507) c508) (mrg c509 c510))))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c511 c512) c513) (mrg (mrg c514 c515) c516)) (mrg (mrg (mrg c517 c518) c519) (mrg c520 c521))) (mrg (mrg (mrg (mrg c522 c523) c524) (mrg (mrg c525 c526) c527)) (mrg (mrg (mrg c528 c529) c530) (mrg c531 c532)))) (mrg (mrg (mrg (mrg (mrg c533 c534) c535) (mrg (mrg c536 c537) c538)) (mrg (mrg (mrg c539 c540) c541) (mrg c542 c543))) (mrg (mrg (mrg (mrg c544 c545) c546) (mrg c547 c548)) (mrg (mrg (mrg c549 c550) c551) (mrg c552 c553))))) (mrg (mrg (mrg (mrg (mrg (mrg c554 c555) c556) (mrg (mrg c557 c558) c559)) (mrg (mrg (mrg c560 c561) c562) (mrg c563 c564))) (mrg (mrg (mrg (mrg c565 c566) c567) (mrg c568 c569)) (mrg (mrg (mrg c570 c571) c572) (mrg c573 c574)))) (mrg (mrg (mrg (mrg (mrg c575 c576) c577) (mrg (mrg c578 c579) c580)) (mrg (mrg (mrg c581 c582) c583) (mrg c584 c585))) (mrg (mrg (mrg (mrg c586 c587) c588) (mrg c589 c590)) (mrg (mrg (mrg c591 c592) c593) (mrg c594 c595)))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c596 c597) c598) (mrg (mrg c599 c600) c601)) (mrg (mrg (mrg c602 c603) c604) (mrg c605 c606))) (mrg (mrg (mrg (mrg c607 c608) c609) (mrg (mrg c610 c611) c612)) (mrg (mrg (mrg c613 c614) c615) (mrg c616 c617)))) (mrg (mrg (mrg (mrg (mrg c618 c619) c620) (mrg (mrg c621 c622) c623)) (mrg (mrg (mrg c624 c625) c626) (mrg c627 c628))) (mrg (mrg (mrg (mrg c629 c630) c631) (mrg c632 c633)) (mrg (mrg (mrg c634 c635) c636) (mrg c637 c638))))) (mrg (mrg (mrg (mrg (mrg (mrg c639 c640) c641) (mrg (mrg c642 c643) c644)) (mrg (mrg (mrg c645 c646) c647) (mrg c648 c649))) (mrg (mrg (mrg (mrg c650 c651) c652) (mrg c653 c654)) (mrg (mrg (mrg c655 c656) c657) (mrg c658 c659)))) (mrg (mrg (mrg (mrg (mrg c660 c661) c662) (mrg (mrg c663 c664) c665)) (mrg (mrg (mrg c666 c667) c668) (mrg c669 c670))) (mrg (mrg (mrg (mrg c671 c672) c673) (mrg c674 c675)) (mrg (mrg (mrg c676 c677) c678) (mrg c679 c680)))))))))

end Erdos677HighMFiniteBand2pow30To2pow32

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1.H3 := by
  intro k m n hk hmn hlo hstrip
  exact Erdos677HighMFiniteBand2pow30To2pow32.band (by omega) (by
    have := le_trans hstrip (min_le_right _ _)
    omega) (le_trans hstrip (min_le_left _ _)) hmn
