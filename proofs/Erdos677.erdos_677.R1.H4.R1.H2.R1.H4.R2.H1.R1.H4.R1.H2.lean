/-
Erdős Problem #677 — Zero-Subgoal Leaf Closing High-m Quadratic Strip in [3127438733, 2^32]
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1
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

private lemma c1160 : S 3127438733 3129673993 := k 27962 (by decide +kernel)
private lemma c1161 : S 3129673993 3131910293 := k 27972 (by decide +kernel)
private lemma c1162 : S 3131910293 3134147477 := k 27982 (by decide +kernel)
private lemma c1163 : S 3134147477 3136385053 := k 27992 (by decide +kernel)
private lemma c1164 : S 3136385053 3138623959 := k 28002 (by decide +kernel)
private lemma c1165 : S 3138623959 3140863129 := k 28012 (by decide +kernel)
private lemma c1166 : S 3140863129 3143103461 := k 28022 (by decide +kernel)
private lemma c1167 : S 3143103461 3145344623 := k 28032 (by decide +kernel)
private lemma c1168 : S 3145344623 3147586349 := k 28042 (by decide +kernel)
private lemma c1169 : S 3147586349 3149828933 := k 28052 (by decide +kernel)
private lemma c1170 : S 3149828933 3152072461 := k 28062 (by decide +kernel)
private lemma c1171 : S 3152072461 3154316849 := k 28072 (by decide +kernel)
private lemma c1172 : S 3154316849 3156561857 := k 28082 (by decide +kernel)
private lemma c1173 : S 3156561857 3158808001 := k 28092 (by decide +kernel)
private lemma c1174 : S 3158808001 3161054627 := k 28102 (by decide +kernel)
private lemma c1175 : S 3161054627 3163301819 := k 28112 (by decide +kernel)
private lemma c1176 : S 3163301819 3165550019 := k 28122 (by decide +kernel)
private lemma c1177 : S 3165550019 3167799001 := k 28132 (by decide +kernel)
private lemma c1178 : S 3167799001 3170049149 := k 28142 (by decide +kernel)
private lemma c1179 : S 3170049149 3172299583 := k 28152 (by decide +kernel)
private lemma c1180 : S 3172299583 3174550823 := k 28162 (by decide +kernel)
private lemma c1181 : S 3174550823 3176802949 := k 28172 (by decide +kernel)
private lemma c1182 : S 3176802949 3179055953 := k 28182 (by decide +kernel)
private lemma c1183 : S 3179055953 3181310273 := k 28192 (by decide +kernel)
private lemma c1184 : S 3181310273 3183564647 := k 28202 (by decide +kernel)
private lemma c1185 : S 3183564647 3185820257 := k 28212 (by decide +kernel)
private lemma c1186 : S 3185820257 3188076503 := k 28222 (by decide +kernel)
private lemma c1187 : S 3188076503 3190333403 := k 28232 (by decide +kernel)
private lemma c1188 : S 3190333403 3192591511 := k 28242 (by decide +kernel)
private lemma c1189 : S 3192591511 3194850251 := k 28252 (by decide +kernel)
private lemma c1190 : S 3194850251 3197109757 := k 28262 (by decide +kernel)
private lemma c1191 : S 3197109757 3199370113 := k 28272 (by decide +kernel)
private lemma c1192 : S 3199370113 3201631273 := k 28282 (by decide +kernel)
private lemma c1193 : S 3201631273 3203893337 := k 28292 (by decide +kernel)
private lemma c1194 : S 3203893337 3206156011 := k 28302 (by decide +kernel)
private lemma c1195 : S 3206156011 3208419527 := k 28312 (by decide +kernel)
private lemma c1196 : S 3208419527 3210683809 := k 28322 (by decide +kernel)
private lemma c1197 : S 3210683809 3212948839 := k 28332 (by decide +kernel)
private lemma c1198 : S 3212948839 3215214593 := k 28342 (by decide +kernel)
private lemma c1199 : S 3215214593 3217481461 := k 28352 (by decide +kernel)
private lemma c1200 : S 3217481461 3219749011 := k 28362 (by decide +kernel)
private lemma c1201 : S 3219749011 3222017111 := k 28372 (by decide +kernel)
private lemma c1202 : S 3222017111 3224286313 := k 28382 (by decide +kernel)
private lemma c1203 : S 3224286313 3226556261 := k 28392 (by decide +kernel)
private lemma c1204 : S 3226556261 3228826987 := k 28402 (by decide +kernel)
private lemma c1205 : S 3228826987 3231098587 := k 28412 (by decide +kernel)
private lemma c1206 : S 3231098587 3233370793 := k 28422 (by decide +kernel)
private lemma c1207 : S 3233370793 3235644107 := k 28432 (by decide +kernel)
private lemma c1208 : S 3235644107 3237918109 := k 28442 (by decide +kernel)
private lemma c1209 : S 3237918109 3240192959 := k 28452 (by decide +kernel)
private lemma c1210 : S 3240192959 3242468167 := k 28462 (by decide +kernel)
private lemma c1211 : S 3242468167 3244744411 := k 28472 (by decide +kernel)
private lemma c1212 : S 3244744411 3247021381 := k 28482 (by decide +kernel)
private lemma c1213 : S 3247021381 3249299311 := k 28492 (by decide +kernel)
private lemma c1214 : S 3249299311 3251577601 := k 28502 (by decide +kernel)
private lemma c1215 : S 3251577601 3253857073 := k 28512 (by decide +kernel)
private lemma c1216 : S 3253857073 3256137433 := k 28522 (by decide +kernel)
private lemma c1217 : S 3256137433 3258418381 := k 28532 (by decide +kernel)
private lemma c1218 : S 3258418381 3260700301 := k 28542 (by decide +kernel)
private lemma c1219 : S 3260700301 3262982971 := k 28552 (by decide +kernel)
private lemma c1220 : S 3262982971 3265266637 := k 28562 (by decide +kernel)
private lemma c1221 : S 3265266637 3267550757 := k 28572 (by decide +kernel)
private lemma c1222 : S 3267550757 3269835857 := k 28582 (by decide +kernel)
private lemma c1223 : S 3269835857 3272121701 := k 28592 (by decide +kernel)
private lemma c1224 : S 3272121701 3274408441 := k 28602 (by decide +kernel)
private lemma c1225 : S 3274408441 3276695861 := k 28612 (by decide +kernel)
private lemma c1226 : S 3276695861 3278984117 := k 28622 (by decide +kernel)
private lemma c1227 : S 3278984117 3281273123 := k 28632 (by decide +kernel)
private lemma c1228 : S 3281273123 3283563089 := k 28642 (by decide +kernel)
private lemma c1229 : S 3283563089 3285853819 := k 28652 (by decide +kernel)
private lemma c1230 : S 3285853819 3288145507 := k 28662 (by decide +kernel)
private lemma c1231 : S 3288145507 3290437483 := k 28672 (by decide +kernel)
private lemma c1232 : S 3290437483 3292730491 := k 28682 (by decide +kernel)
private lemma c1233 : S 3292730491 3295024489 := k 28692 (by decide +kernel)
private lemma c1234 : S 3295024489 3297319429 := k 28702 (by decide +kernel)
private lemma c1235 : S 3297319429 3299615087 := k 28712 (by decide +kernel)
private lemma c1236 : S 3299615087 3301911323 := k 28722 (by decide +kernel)
private lemma c1237 : S 3301911323 3304208527 := k 28732 (by decide +kernel)
private lemma c1238 : S 3304208527 3306506537 := k 28742 (by decide +kernel)
private lemma c1239 : S 3306506537 3308805281 := k 28752 (by decide +kernel)
private lemma c1240 : S 3308805281 3311104697 := k 28762 (by decide +kernel)
private lemma c1241 : S 3311104697 3313404977 := k 28772 (by decide +kernel)
private lemma c1242 : S 3313404977 3315706253 := k 28782 (by decide +kernel)
private lemma c1243 : S 3315706253 3318008017 := k 28792 (by decide +kernel)
private lemma c1244 : S 3318008017 3320310871 := k 28802 (by decide +kernel)
private lemma c1245 : S 3320310871 3322614649 := k 28812 (by decide +kernel)
private lemma c1246 : S 3322614649 3324919069 := k 28822 (by decide +kernel)
private lemma c1247 : S 3324919069 3327224191 := k 28832 (by decide +kernel)
private lemma c1248 : S 3327224191 3329530153 := k 28842 (by decide +kernel)
private lemma c1249 : S 3329530153 3331836881 := k 28852 (by decide +kernel)
private lemma c1250 : S 3331836881 3334144367 := k 28862 (by decide +kernel)
private lemma c1251 : S 3334144367 3336452807 := k 28872 (by decide +kernel)
private lemma c1252 : S 3336452807 3338761639 := k 28882 (by decide +kernel)
private lemma c1253 : S 3338761639 3341071381 := k 28892 (by decide +kernel)
private lemma c1254 : S 3341071381 3343382167 := k 28902 (by decide +kernel)
private lemma c1255 : S 3343382167 3345693541 := k 28910 (by decide +kernel)
private lemma c1256 : S 3345693541 3348005831 := k 28920 (by decide +kernel)
private lemma c1257 : S 3348005831 3350318561 := k 28930 (by decide +kernel)
private lemma c1258 : S 3350318561 3352632121 := k 28940 (by decide +kernel)
private lemma c1259 : S 3352632121 3354946627 := k 28950 (by decide +kernel)
private lemma c1260 : S 3354946627 3357262201 := k 28960 (by decide +kernel)
private lemma c1261 : S 3357262201 3359578379 := k 28970 (by decide +kernel)
private lemma c1262 : S 3359578379 3361895309 := k 28980 (by decide +kernel)
private lemma c1263 : S 3361895309 3364213091 := k 28990 (by decide +kernel)
private lemma c1264 : S 3364213091 3366531191 := k 29000 (by decide +kernel)
private lemma c1265 : S 3366531191 3368850487 := k 29010 (by decide +kernel)
private lemma c1266 : S 3368850487 3371170573 := k 29020 (by decide +kernel)
private lemma c1267 : S 3371170573 3373491647 := k 29030 (by decide +kernel)
private lemma c1268 : S 3373491647 3375812977 := k 29040 (by decide +kernel)
private lemma c1269 : S 3375812977 3378135643 := k 29050 (by decide +kernel)
private lemma c1270 : S 3378135643 3380458871 := k 29060 (by decide +kernel)
private lemma c1271 : S 3380458871 3382783067 := k 29070 (by decide +kernel)
private lemma c1272 : S 3382783067 3385108087 := k 29080 (by decide +kernel)
private lemma c1273 : S 3385108087 3387433853 := k 29090 (by decide +kernel)
private lemma c1274 : S 3387433853 3389760527 := k 29100 (by decide +kernel)
private lemma c1275 : S 3389760527 3392088041 := k 29110 (by decide +kernel)
private lemma c1276 : S 3392088041 3394416133 := k 29120 (by decide +kernel)
private lemma c1277 : S 3394416133 3396745069 := k 29130 (by decide +kernel)
private lemma c1278 : S 3396745069 3399074831 := k 29140 (by decide +kernel)
private lemma c1279 : S 3399074831 3401405729 := k 29150 (by decide +kernel)
private lemma c1280 : S 3401405729 3403737019 := k 29160 (by decide +kernel)
private lemma c1281 : S 3403737019 3406068851 := k 29170 (by decide +kernel)
private lemma c1282 : S 3406068851 3408401917 := k 29180 (by decide +kernel)
private lemma c1283 : S 3408401917 3410735407 := k 29190 (by decide +kernel)
private lemma c1284 : S 3410735407 3413069971 := k 29200 (by decide +kernel)
private lemma c1285 : S 3413069971 3415405457 := k 29210 (by decide +kernel)
private lemma c1286 : S 3415405457 3417741683 := k 29220 (by decide +kernel)
private lemma c1287 : S 3417741683 3420078517 := k 29230 (by decide +kernel)
private lemma c1288 : S 3420078517 3422416373 := k 29240 (by decide +kernel)
private lemma c1289 : S 3422416373 3424755151 := k 29250 (by decide +kernel)
private lemma c1290 : S 3424755151 3427094621 := k 29260 (by decide +kernel)
private lemma c1291 : S 3427094621 3429434779 := k 29270 (by decide +kernel)
private lemma c1292 : S 3429434779 3431775731 := k 29280 (by decide +kernel)
private lemma c1293 : S 3431775731 3434117131 := k 29290 (by decide +kernel)
private lemma c1294 : S 3434117131 3436459501 := k 29300 (by decide +kernel)
private lemma c1295 : S 3436459501 3438802877 := k 29310 (by decide +kernel)
private lemma c1296 : S 3438802877 3441146959 := k 29320 (by decide +kernel)
private lemma c1297 : S 3441146959 3443492023 := k 29330 (by decide +kernel)
private lemma c1298 : S 3443492023 3445837919 := k 29340 (by decide +kernel)
private lemma c1299 : S 3445837919 3448184497 := k 29350 (by decide +kernel)
private lemma c1300 : S 3448184497 3450531893 := k 29360 (by decide +kernel)
private lemma c1301 : S 3450531893 3452879977 := k 29370 (by decide +kernel)
private lemma c1302 : S 3452879977 3455228479 := k 29380 (by decide +kernel)
private lemma c1303 : S 3455228479 3457578151 := k 29390 (by decide +kernel)
private lemma c1304 : S 3457578151 3459929021 := k 29400 (by decide +kernel)
private lemma c1305 : S 3459929021 3462280147 := k 29410 (by decide +kernel)
private lemma c1306 : S 3462280147 3464632583 := k 29420 (by decide +kernel)
private lemma c1307 : S 3464632583 3466985603 := k 29430 (by decide +kernel)
private lemma c1308 : S 3466985603 3469339147 := k 29440 (by decide +kernel)
private lemma c1309 : S 3469339147 3471693629 := k 29450 (by decide +kernel)
private lemma c1310 : S 3471693629 3474049001 := k 29460 (by decide +kernel)
private lemma c1311 : S 3474049001 3476405329 := k 29470 (by decide +kernel)
private lemma c1312 : S 3476405329 3478762109 := k 29480 (by decide +kernel)
private lemma c1313 : S 3478762109 3481120133 := k 29490 (by decide +kernel)
private lemma c1314 : S 3481120133 3483478507 := k 29500 (by decide +kernel)
private lemma c1315 : S 3483478507 3485837731 := k 29510 (by decide +kernel)
private lemma c1316 : S 3485837731 3488197771 := k 29520 (by decide +kernel)
private lemma c1317 : S 3488197771 3490558693 := k 29530 (by decide +kernel)
private lemma c1318 : S 3490558693 3492920251 := k 29540 (by decide +kernel)
private lemma c1319 : S 3492920251 3495283013 := k 29550 (by decide +kernel)
private lemma c1320 : S 3495283013 3497646349 := k 29560 (by decide +kernel)
private lemma c1321 : S 3497646349 3500010289 := k 29570 (by decide +kernel)
private lemma c1322 : S 3500010289 3502374919 := k 29580 (by decide +kernel)
private lemma c1323 : S 3502374919 3504740923 := k 29590 (by decide +kernel)
private lemma c1324 : S 3504740923 3507107543 := k 29600 (by decide +kernel)
private lemma c1325 : S 3507107543 3509474957 := k 29610 (by decide +kernel)
private lemma c1326 : S 3509474957 3511843273 := k 29620 (by decide +kernel)
private lemma c1327 : S 3511843273 3514212269 := k 29630 (by decide +kernel)
private lemma c1328 : S 3514212269 3516582029 := k 29640 (by decide +kernel)
private lemma c1329 : S 3516582029 3518952559 := k 29650 (by decide +kernel)
private lemma c1330 : S 3518952559 3521323957 := k 29660 (by decide +kernel)
private lemma c1331 : S 3521323957 3523696247 := k 29670 (by decide +kernel)
private lemma c1332 : S 3523696247 3526069121 := k 29680 (by decide +kernel)
private lemma c1333 : S 3526069121 3528442751 := k 29690 (by decide +kernel)
private lemma c1334 : S 3528442751 3530817617 := k 29700 (by decide +kernel)
private lemma c1335 : S 3530817617 3533193263 := k 29710 (by decide +kernel)
private lemma c1336 : S 3533193263 3535569187 := k 29720 (by decide +kernel)
private lemma c1337 : S 3535569187 3537946283 := k 29730 (by decide +kernel)
private lemma c1338 : S 3537946283 3540323849 := k 29740 (by decide +kernel)
private lemma c1339 : S 3540323849 3542702281 := k 29750 (by decide +kernel)
private lemma c1340 : S 3542702281 3545081711 := k 29760 (by decide +kernel)
private lemma c1341 : S 3545081711 3547461509 := k 29770 (by decide +kernel)
private lemma c1342 : S 3547461509 3549842473 := k 29780 (by decide +kernel)
private lemma c1343 : S 3549842473 3552224371 := k 29790 (by decide +kernel)
private lemma c1344 : S 3552224371 3554606813 := k 29800 (by decide +kernel)
private lemma c1345 : S 3554606813 3556990069 := k 29810 (by decide +kernel)
private lemma c1346 : S 3556990069 3559374521 := k 29820 (by decide +kernel)
private lemma c1347 : S 3559374521 3561759631 := k 29830 (by decide +kernel)
private lemma c1348 : S 3561759631 3564145231 := k 29840 (by decide +kernel)
private lemma c1349 : S 3564145231 3566531747 := k 29850 (by decide +kernel)
private lemma c1350 : S 3566531747 3568919111 := k 29860 (by decide +kernel)
private lemma c1351 : S 3568919111 3571307219 := k 29870 (by decide +kernel)
private lemma c1352 : S 3571307219 3573696043 := k 29880 (by decide +kernel)
private lemma c1353 : S 3573696043 3576085783 := k 29890 (by decide +kernel)
private lemma c1354 : S 3576085783 3578476163 := k 29900 (by decide +kernel)
private lemma c1355 : S 3578476163 3580867333 := k 29910 (by decide +kernel)
private lemma c1356 : S 3580867333 3583259051 := k 29920 (by decide +kernel)
private lemma c1357 : S 3583259051 3585652117 := k 29930 (by decide +kernel)
private lemma c1358 : S 3585652117 3588046117 := k 29940 (by decide +kernel)
private lemma c1359 : S 3588046117 3590440363 := k 29950 (by decide +kernel)
private lemma c1360 : S 3590440363 3592835377 := k 29960 (by decide +kernel)
private lemma c1361 : S 3592835377 3595231597 := k 29970 (by decide +kernel)
private lemma c1362 : S 3595231597 3597628627 := k 29980 (by decide +kernel)
private lemma c1363 : S 3597628627 3600026477 := k 29990 (by decide +kernel)
private lemma c1364 : S 3600026477 3602425049 := k 30000 (by decide +kernel)
private lemma c1365 : S 3602425049 3604824541 := k 30010 (by decide +kernel)
private lemma c1366 : S 3604824541 3607224661 := k 30020 (by decide +kernel)
private lemma c1367 : S 3607224661 3609625739 := k 30030 (by decide +kernel)
private lemma c1368 : S 3609625739 3612027481 := k 30040 (by decide +kernel)
private lemma c1369 : S 3612027481 3614429911 := k 30050 (by decide +kernel)
private lemma c1370 : S 3614429911 3616833211 := k 30060 (by decide +kernel)
private lemma c1371 : S 3616833211 3619237187 := k 30070 (by decide +kernel)
private lemma c1372 : S 3619237187 3621641921 := k 30080 (by decide +kernel)
private lemma c1373 : S 3621641921 3624047731 := k 30090 (by decide +kernel)
private lemma c1374 : S 3624047731 3626454197 := k 30100 (by decide +kernel)
private lemma c1375 : S 3626454197 3628861697 := k 30110 (by decide +kernel)
private lemma c1376 : S 3628861697 3631269833 := k 30120 (by decide +kernel)
private lemma c1377 : S 3631269833 3633678691 := k 30130 (by decide +kernel)
private lemma c1378 : S 3633678691 3636088637 := k 30140 (by decide +kernel)
private lemma c1379 : S 3636088637 3638499493 := k 30150 (by decide +kernel)
private lemma c1380 : S 3638499493 3640911143 := k 30160 (by decide +kernel)
private lemma c1381 : S 3640911143 3643322959 := k 30170 (by decide +kernel)
private lemma c1382 : S 3643322959 3645735887 := k 30180 (by decide +kernel)
private lemma c1383 : S 3645735887 3648149509 := k 30190 (by decide +kernel)
private lemma c1384 : S 3648149509 3650564321 := k 30200 (by decide +kernel)
private lemma c1385 : S 3650564321 3652979527 := k 30210 (by decide +kernel)
private lemma c1386 : S 3652979527 3655395383 := k 30220 (by decide +kernel)
private lemma c1387 : S 3655395383 3657812287 := k 30230 (by decide +kernel)
private lemma c1388 : S 3657812287 3660229877 := k 30240 (by decide +kernel)
private lemma c1389 : S 3660229877 3662648329 := k 30250 (by decide +kernel)
private lemma c1390 : S 3662648329 3665067493 := k 30260 (by decide +kernel)
private lemma c1391 : S 3665067493 3667487851 := k 30270 (by decide +kernel)
private lemma c1392 : S 3667487851 3669908861 := k 30280 (by decide +kernel)
private lemma c1393 : S 3669908861 3672330449 := k 30290 (by decide +kernel)
private lemma c1394 : S 3672330449 3674753179 := k 30300 (by decide +kernel)
private lemma c1395 : S 3674753179 3677176649 := k 30310 (by decide +kernel)
private lemma c1396 : S 3677176649 3679600643 := k 30320 (by decide +kernel)
private lemma c1397 : S 3679600643 3682025999 := k 30330 (by decide +kernel)
private lemma c1398 : S 3682025999 3684451613 := k 30340 (by decide +kernel)
private lemma c1399 : S 3684451613 3686878207 := k 30350 (by decide +kernel)
private lemma c1400 : S 3686878207 3689305427 := k 30360 (by decide +kernel)
private lemma c1401 : S 3689305427 3691733561 := k 30370 (by decide +kernel)
private lemma c1402 : S 3691733561 3694162711 := k 30380 (by decide +kernel)
private lemma c1403 : S 3694162711 3696592553 := k 30390 (by decide +kernel)
private lemma c1404 : S 3696592553 3699023057 := k 30400 (by decide +kernel)
private lemma c1405 : S 3699023057 3701454223 := k 30410 (by decide +kernel)
private lemma c1406 : S 3701454223 3703886117 := k 30420 (by decide +kernel)
private lemma c1407 : S 3703886117 3706319003 := k 30430 (by decide +kernel)
private lemma c1408 : S 3706319003 3708752923 := k 30440 (by decide +kernel)
private lemma c1409 : S 3708752923 3711187577 := k 30450 (by decide +kernel)
private lemma c1410 : S 3711187577 3713623037 := k 30460 (by decide +kernel)
private lemma c1411 : S 3713623037 3716059099 := k 30470 (by decide +kernel)
private lemma c1412 : S 3716059099 3718496161 := k 30480 (by decide +kernel)
private lemma c1413 : S 3718496161 3720933877 := k 30490 (by decide +kernel)
private lemma c1414 : S 3720933877 3723372491 := k 30500 (by decide +kernel)
private lemma c1415 : S 3723372491 3725812121 := k 30510 (by decide +kernel)
private lemma c1416 : S 3725812121 3728252197 := k 30520 (by decide +kernel)
private lemma c1417 : S 3728252197 3730693097 := k 30530 (by decide +kernel)
private lemma c1418 : S 3730693097 3733135031 := k 30540 (by decide +kernel)
private lemma c1419 : S 3733135031 3735577693 := k 30550 (by decide +kernel)
private lemma c1420 : S 3735577693 3738020987 := k 30560 (by decide +kernel)
private lemma c1421 : S 3738020987 3740465083 := k 30570 (by decide +kernel)
private lemma c1422 : S 3740465083 3742910159 := k 30580 (by decide +kernel)
private lemma c1423 : S 3742910159 3745355729 := k 30590 (by decide +kernel)
private lemma c1424 : S 3745355729 3747802561 := k 30600 (by decide +kernel)
private lemma c1425 : S 3747802561 3750249823 := k 30610 (by decide +kernel)
private lemma c1426 : S 3750249823 3752697587 := k 30620 (by decide +kernel)
private lemma c1427 : S 3752697587 3755146481 := k 30630 (by decide +kernel)
private lemma c1428 : S 3755146481 3757596391 := k 30640 (by decide +kernel)
private lemma c1429 : S 3757596391 3760046711 := k 30650 (by decide +kernel)
private lemma c1430 : S 3760046711 3762498053 := k 30660 (by decide +kernel)
private lemma c1431 : S 3762498053 3764950313 := k 30670 (by decide +kernel)
private lemma c1432 : S 3764950313 3767403461 := k 30680 (by decide +kernel)
private lemma c1433 : S 3767403461 3769857271 := k 30690 (by decide +kernel)
private lemma c1434 : S 3769857271 3772311671 := k 30700 (by decide +kernel)
private lemma c1435 : S 3772311671 3774767137 := k 30710 (by decide +kernel)
private lemma c1436 : S 3774767137 3777223409 := k 30720 (by decide +kernel)
private lemma c1437 : S 3777223409 3779680253 := k 30730 (by decide +kernel)
private lemma c1438 : S 3779680253 3782137969 := k 30740 (by decide +kernel)
private lemma c1439 : S 3782137969 3784596547 := k 30750 (by decide +kernel)
private lemma c1440 : S 3784596547 3787056073 := k 30760 (by decide +kernel)
private lemma c1441 : S 3787056073 3789515941 := k 30770 (by decide +kernel)
private lemma c1442 : S 3789515941 3791976917 := k 30780 (by decide +kernel)
private lemma c1443 : S 3791976917 3794438579 := k 30790 (by decide +kernel)
private lemma c1444 : S 3794438579 3796901371 := k 30800 (by decide +kernel)
private lemma c1445 : S 3796901371 3799364689 := k 30810 (by decide +kernel)
private lemma c1446 : S 3799364689 3801828859 := k 30820 (by decide +kernel)
private lemma c1447 : S 3801828859 3804293707 := k 30830 (by decide +kernel)
private lemma c1448 : S 3804293707 3806759401 := k 30840 (by decide +kernel)
private lemma c1449 : S 3806759401 3809225579 := k 30850 (by decide +kernel)
private lemma c1450 : S 3809225579 3811693001 := k 30860 (by decide +kernel)
private lemma c1451 : S 3811693001 3814160807 := k 30870 (by decide +kernel)
private lemma c1452 : S 3814160807 3816629743 := k 30880 (by decide +kernel)
private lemma c1453 : S 3816629743 3819099743 := k 30890 (by decide +kernel)
private lemma c1454 : S 3819099743 3821570399 := k 30900 (by decide +kernel)
private lemma c1455 : S 3821570399 3824041813 := k 30910 (by decide +kernel)
private lemma c1456 : S 3824041813 3826513939 := k 30920 (by decide +kernel)
private lemma c1457 : S 3826513939 3828986983 := k 30930 (by decide +kernel)
private lemma c1458 : S 3828986983 3831460879 := k 30940 (by decide +kernel)
private lemma c1459 : S 3831460879 3833935411 := k 30950 (by decide +kernel)
private lemma c1460 : S 3833935411 3836410751 := k 30960 (by decide +kernel)
private lemma c1461 : S 3836410751 3838887223 := k 30970 (by decide +kernel)
private lemma c1462 : S 3838887223 3841363921 := k 30980 (by decide +kernel)
private lemma c1463 : S 3841363921 3843841849 := k 30990 (by decide +kernel)
private lemma c1464 : S 3843841849 3846320327 := k 31000 (by decide +kernel)
private lemma c1465 : S 3846320327 3848799719 := k 31010 (by decide +kernel)
private lemma c1466 : S 3848799719 3851280091 := k 31020 (by decide +kernel)
private lemma c1467 : S 3851280091 3853760951 := k 31030 (by decide +kernel)
private lemma c1468 : S 3853760951 3856242763 := k 31040 (by decide +kernel)
private lemma c1469 : S 3856242763 3858725317 := k 31050 (by decide +kernel)
private lemma c1470 : S 3858725317 3861208817 := k 31060 (by decide +kernel)
private lemma c1471 : S 3861208817 3863692919 := k 31070 (by decide +kernel)
private lemma c1472 : S 3863692919 3866177753 := k 31080 (by decide +kernel)
private lemma c1473 : S 3866177753 3868663523 := k 31090 (by decide +kernel)
private lemma c1474 : S 3868663523 3871150163 := k 31100 (by decide +kernel)
private lemma c1475 : S 3871150163 3873637741 := k 31110 (by decide +kernel)
private lemma c1476 : S 3873637741 3876125753 := k 31120 (by decide +kernel)
private lemma c1477 : S 3876125753 3878614633 := k 31130 (by decide +kernel)
private lemma c1478 : S 3878614633 3881104439 := k 31140 (by decide +kernel)
private lemma c1479 : S 3881104439 3883594973 := k 31150 (by decide +kernel)
private lemma c1480 : S 3883594973 3886086341 := k 31160 (by decide +kernel)
private lemma c1481 : S 3886086341 3888578321 := k 31170 (by decide +kernel)
private lemma c1482 : S 3888578321 3891071329 := k 31180 (by decide +kernel)
private lemma c1483 : S 3891071329 3893565133 := k 31190 (by decide +kernel)
private lemma c1484 : S 3893565133 3896059771 := k 31200 (by decide +kernel)
private lemma c1485 : S 3896059771 3898554683 := k 31210 (by decide +kernel)
private lemma c1486 : S 3898554683 3901050841 := k 31220 (by decide +kernel)
private lemma c1487 : S 3901050841 3903548057 := k 31230 (by decide +kernel)
private lemma c1488 : S 3903548057 3906045881 := k 31240 (by decide +kernel)
private lemma c1489 : S 3906045881 3908544467 := k 31250 (by decide +kernel)
private lemma c1490 : S 3908544467 3911043827 := k 31260 (by decide +kernel)
private lemma c1491 : S 3911043827 3913543897 := k 31270 (by decide +kernel)
private lemma c1492 : S 3913543897 3916045019 := k 31280 (by decide +kernel)
private lemma c1493 : S 3916045019 3918546689 := k 31290 (by decide +kernel)
private lemma c1494 : S 3918546689 3921049403 := k 31300 (by decide +kernel)
private lemma c1495 : S 3921049403 3923552551 := k 31310 (by decide +kernel)
private lemma c1496 : S 3923552551 3926056777 := k 31320 (by decide +kernel)
private lemma c1497 : S 3926056777 3928561547 := k 31330 (by decide +kernel)
private lemma c1498 : S 3928561547 3931067171 := k 31340 (by decide +kernel)
private lemma c1499 : S 3931067171 3933573929 := k 31350 (by decide +kernel)
private lemma c1500 : S 3933573929 3936081353 := k 31360 (by decide +kernel)
private lemma c1501 : S 3936081353 3938589619 := k 31370 (by decide +kernel)
private lemma c1502 : S 3938589619 3941098717 := k 31380 (by decide +kernel)
private lemma c1503 : S 3941098717 3943607917 := k 31390 (by decide +kernel)
private lemma c1504 : S 3943607917 3946118411 := k 31400 (by decide +kernel)
private lemma c1505 : S 3946118411 3948629801 := k 31410 (by decide +kernel)
private lemma c1506 : S 3948629801 3951141823 := k 31420 (by decide +kernel)
private lemma c1507 : S 3951141823 3953654699 := k 31430 (by decide +kernel)
private lemma c1508 : S 3953654699 3956168627 := k 31440 (by decide +kernel)
private lemma c1509 : S 3956168627 3958682977 := k 31450 (by decide +kernel)
private lemma c1510 : S 3958682977 3961198139 := k 31460 (by decide +kernel)
private lemma c1511 : S 3961198139 3963714151 := k 31470 (by decide +kernel)
private lemma c1512 : S 3963714151 3966230921 := k 31480 (by decide +kernel)
private lemma c1513 : S 3966230921 3968748503 := k 31490 (by decide +kernel)
private lemma c1514 : S 3968748503 3971266919 := k 31500 (by decide +kernel)
private lemma c1515 : S 3971266919 3973786129 := k 31508 (by decide +kernel)
private lemma c1516 : S 3973786129 3976306099 := k 31518 (by decide +kernel)
private lemma c1517 : S 3976306099 3978827009 := k 31528 (by decide +kernel)
private lemma c1518 : S 3978827009 3981348373 := k 31538 (by decide +kernel)
private lemma c1519 : S 3981348373 3983870717 := k 31548 (by decide +kernel)
private lemma c1520 : S 3983870717 3986393651 := k 31558 (by decide +kernel)
private lemma c1521 : S 3986393651 3988917671 := k 31568 (by decide +kernel)
private lemma c1522 : S 3988917671 3991442459 := k 31578 (by decide +kernel)
private lemma c1523 : S 3991442459 3993967951 := k 31588 (by decide +kernel)
private lemma c1524 : S 3993967951 3996494477 := k 31598 (by decide +kernel)
private lemma c1525 : S 3996494477 3999021391 := k 31608 (by decide +kernel)
private lemma c1526 : S 3999021391 4001549173 := k 31618 (by decide +kernel)
private lemma c1527 : S 4001549173 4004077849 := k 31628 (by decide +kernel)
private lemma c1528 : S 4004077849 4006607509 := k 31638 (by decide +kernel)
private lemma c1529 : S 4006607509 4009137721 := k 31648 (by decide +kernel)
private lemma c1530 : S 4009137721 4011669017 := k 31658 (by decide +kernel)
private lemma c1531 : S 4011669017 4014201101 := k 31668 (by decide +kernel)
private lemma c1532 : S 4014201101 4016733751 := k 31678 (by decide +kernel)
private lemma c1533 : S 4016733751 4019267167 := k 31688 (by decide +kernel)
private lemma c1534 : S 4019267167 4021801601 := k 31698 (by decide +kernel)
private lemma c1535 : S 4021801601 4024336807 := k 31708 (by decide +kernel)
private lemma c1536 : S 4024336807 4026872699 := k 31718 (by decide +kernel)
private lemma c1537 : S 4026872699 4029409469 := k 31728 (by decide +kernel)
private lemma c1538 : S 4029409469 4031947063 := k 31738 (by decide +kernel)
private lemma c1539 : S 4031947063 4034485253 := k 31748 (by decide +kernel)
private lemma c1540 : S 4034485253 4037024609 := k 31758 (by decide +kernel)
private lemma c1541 : S 4037024609 4039564703 := k 31768 (by decide +kernel)
private lemma c1542 : S 4039564703 4042105303 := k 31778 (by decide +kernel)
private lemma c1543 : S 4042105303 4044647003 := k 31788 (by decide +kernel)
private lemma c1544 : S 4044647003 4047188947 := k 31798 (by decide +kernel)
private lemma c1545 : S 4047188947 4049731811 := k 31808 (by decide +kernel)
private lemma c1546 : S 4049731811 4052275837 := k 31818 (by decide +kernel)
private lemma c1547 : S 4052275837 4054820459 := k 31828 (by decide +kernel)
private lemma c1548 : S 4054820459 4057365847 := k 31838 (by decide +kernel)
private lemma c1549 : S 4057365847 4059912253 := k 31848 (by decide +kernel)
private lemma c1550 : S 4059912253 4062459679 := k 31858 (by decide +kernel)
private lemma c1551 : S 4062459679 4065007643 := k 31868 (by decide +kernel)
private lemma c1552 : S 4065007643 4067556707 := k 31878 (by decide +kernel)
private lemma c1553 : S 4067556707 4070106179 := k 31888 (by decide +kernel)
private lemma c1554 : S 4070106179 4072656767 := k 31898 (by decide +kernel)
private lemma c1555 : S 4072656767 4075208063 := k 31908 (by decide +kernel)
private lemma c1556 : S 4075208063 4077760109 := k 31918 (by decide +kernel)
private lemma c1557 : S 4077760109 4080312983 := k 31928 (by decide +kernel)
private lemma c1558 : S 4080312983 4082866763 := k 31938 (by decide +kernel)
private lemma c1559 : S 4082866763 4085420681 := k 31948 (by decide +kernel)
private lemma c1560 : S 4085420681 4087975937 := k 31958 (by decide +kernel)
private lemma c1561 : S 4087975937 4090532227 := k 31968 (by decide +kernel)
private lemma c1562 : S 4090532227 4093089023 := k 31978 (by decide +kernel)
private lemma c1563 : S 4093089023 4095646493 := k 31988 (by decide +kernel)
private lemma c1564 : S 4095646493 4098205229 := k 31998 (by decide +kernel)
private lemma c1565 : S 4098205229 4100764651 := k 32008 (by decide +kernel)
private lemma c1566 : S 4100764651 4103324669 := k 32018 (by decide +kernel)
private lemma c1567 : S 4103324669 4105885367 := k 32028 (by decide +kernel)
private lemma c1568 : S 4105885367 4108446809 := k 32038 (by decide +kernel)
private lemma c1569 : S 4108446809 4111009163 := k 32048 (by decide +kernel)
private lemma c1570 : S 4111009163 4113572153 := k 32058 (by decide +kernel)
private lemma c1571 : S 4113572153 4116136319 := k 32068 (by decide +kernel)
private lemma c1572 : S 4116136319 4118701123 := k 32078 (by decide +kernel)
private lemma c1573 : S 4118701123 4121266921 := k 32088 (by decide +kernel)
private lemma c1574 : S 4121266921 4123833319 := k 32098 (by decide +kernel)
private lemma c1575 : S 4123833319 4126400689 := k 32108 (by decide +kernel)
private lemma c1576 : S 4126400689 4128968411 := k 32118 (by decide +kernel)
private lemma c1577 : S 4128968411 4131536933 := k 32128 (by decide +kernel)
private lemma c1578 : S 4131536933 4134106489 := k 32138 (by decide +kernel)
private lemma c1579 : S 4134106489 4136676991 := k 32148 (by decide +kernel)
private lemma c1580 : S 4136676991 4139248103 := k 32158 (by decide +kernel)
private lemma c1581 : S 4139248103 4141819949 := k 32168 (by decide +kernel)
private lemma c1582 : S 4141819949 4144392781 := k 32178 (by decide +kernel)
private lemma c1583 : S 4144392781 4146966469 := k 32188 (by decide +kernel)
private lemma c1584 : S 4146966469 4149540613 := k 32198 (by decide +kernel)
private lemma c1585 : S 4149540613 4152115651 := k 32208 (by decide +kernel)
private lemma c1586 : S 4152115651 4154691577 := k 32218 (by decide +kernel)
private lemma c1587 : S 4154691577 4157268439 := k 32228 (by decide +kernel)
private lemma c1588 : S 4157268439 4159845983 := k 32238 (by decide +kernel)
private lemma c1589 : S 4159845983 4162424141 := k 32248 (by decide +kernel)
private lemma c1590 : S 4162424141 4165003267 := k 32258 (by decide +kernel)
private lemma c1591 : S 4165003267 4167583163 := k 32268 (by decide +kernel)
private lemma c1592 : S 4167583163 4170163769 := k 32278 (by decide +kernel)
private lemma c1593 : S 4170163769 4172745133 := k 32288 (by decide +kernel)
private lemma c1594 : S 4172745133 4175327557 := k 32298 (by decide +kernel)
private lemma c1595 : S 4175327557 4177910479 := k 32308 (by decide +kernel)
private lemma c1596 : S 4177910479 4180494403 := k 32318 (by decide +kernel)
private lemma c1597 : S 4180494403 4183078957 := k 32328 (by decide +kernel)
private lemma c1598 : S 4183078957 4185664433 := k 32338 (by decide +kernel)
private lemma c1599 : S 4185664433 4188250589 := k 32348 (by decide +kernel)
private lemma c1600 : S 4188250589 4190837633 := k 32358 (by decide +kernel)
private lemma c1601 : S 4190837633 4193425627 := k 32368 (by decide +kernel)
private lemma c1602 : S 4193425627 4196014391 := k 32378 (by decide +kernel)
private lemma c1603 : S 4196014391 4198603631 := k 32388 (by decide +kernel)
private lemma c1604 : S 4198603631 4201193881 := k 32398 (by decide +kernel)
private lemma c1605 : S 4201193881 4203784873 := k 32408 (by decide +kernel)
private lemma c1606 : S 4203784873 4206376789 := k 32418 (by decide +kernel)
private lemma c1607 : S 4206376789 4208969689 := k 32428 (by decide +kernel)
private lemma c1608 : S 4208969689 4211563397 := k 32438 (by decide +kernel)
private lemma c1609 : S 4211563397 4214157713 := k 32448 (by decide +kernel)
private lemma c1610 : S 4214157713 4216752829 := k 32458 (by decide +kernel)
private lemma c1611 : S 4216752829 4219348723 := k 32468 (by decide +kernel)
private lemma c1612 : S 4219348723 4221945323 := k 32478 (by decide +kernel)
private lemma c1613 : S 4221945323 4224542711 := k 32488 (by decide +kernel)
private lemma c1614 : S 4224542711 4227140917 := k 32498 (by decide +kernel)
private lemma c1615 : S 4227140917 4229740079 := k 32508 (by decide +kernel)
private lemma c1616 : S 4229740079 4232339983 := k 32518 (by decide +kernel)
private lemma c1617 : S 4232339983 4234940641 := k 32528 (by decide +kernel)
private lemma c1618 : S 4234940641 4237542409 := k 32538 (by decide +kernel)
private lemma c1619 : S 4237542409 4240144793 := k 32548 (by decide +kernel)
private lemma c1620 : S 4240144793 4242747541 := k 32558 (by decide +kernel)
private lemma c1621 : S 4242747541 4245351679 := k 32568 (by decide +kernel)
private lemma c1622 : S 4245351679 4247956543 := k 32578 (by decide +kernel)
private lemma c1623 : S 4247956543 4250561879 := k 32588 (by decide +kernel)
private lemma c1624 : S 4250561879 4253168131 := k 32598 (by decide +kernel)
private lemma c1625 : S 4253168131 4255775347 := k 32608 (by decide +kernel)
private lemma c1626 : S 4255775347 4258383383 := k 32618 (by decide +kernel)
private lemma c1627 : S 4258383383 4260992201 := k 32628 (by decide +kernel)
private lemma c1628 : S 4260992201 4263602029 := k 32638 (by decide +kernel)
private lemma c1629 : S 4263602029 4266212383 := k 32648 (by decide +kernel)
private lemma c1630 : S 4266212383 4268823869 := k 32658 (by decide +kernel)
private lemma c1631 : S 4268823869 4271435689 := k 32668 (by decide +kernel)
private lemma c1632 : S 4271435689 4274048329 := k 32678 (by decide +kernel)
private lemma c1633 : S 4274048329 4276661843 := k 32688 (by decide +kernel)
private lemma c1634 : S 4276661843 4279276039 := k 32698 (by decide +kernel)
private lemma c1635 : S 4279276039 4281891127 := k 32708 (by decide +kernel)
private lemma c1636 : S 4281891127 4284507109 := k 32718 (by decide +kernel)
private lemma c1637 : S 4284507109 4287123949 := k 32728 (by decide +kernel)
private lemma c1638 : S 4287123949 4289741179 := k 32738 (by decide +kernel)
private lemma c1639 : S 4289741179 4292359649 := k 32748 (by decide +kernel)
private lemma c1640 : S 4292359649 4294978873 := k 32758 (by decide +kernel)

private lemma band : S 3127438733 4294978873 :=
  (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c1160 (mrg c1161 c1162)) (mrg (mrg c1163 c1164) (mrg c1165 c1166))) (mrg (mrg (mrg c1167 c1168) (mrg c1169 c1170)) (mrg (mrg c1171 c1172) (mrg c1173 c1174)))) (mrg (mrg (mrg c1175 (mrg c1176 c1177)) (mrg (mrg c1178 c1179) (mrg c1180 c1181))) (mrg (mrg (mrg c1182 c1183) (mrg c1184 c1185)) (mrg (mrg c1186 c1187) (mrg c1188 c1189))))) (mrg (mrg (mrg (mrg c1190 (mrg c1191 c1192)) (mrg (mrg c1193 c1194) (mrg c1195 c1196))) (mrg (mrg (mrg c1197 c1198) (mrg c1199 c1200)) (mrg (mrg c1201 c1202) (mrg c1203 c1204)))) (mrg (mrg (mrg c1205 (mrg c1206 c1207)) (mrg (mrg c1208 c1209) (mrg c1210 c1211))) (mrg (mrg (mrg c1212 c1213) (mrg c1214 c1215)) (mrg (mrg c1216 c1217) (mrg c1218 c1219)))))) (mrg (mrg (mrg (mrg (mrg c1220 (mrg c1221 c1222)) (mrg (mrg c1223 c1224) (mrg c1225 c1226))) (mrg (mrg (mrg c1227 c1228) (mrg c1229 c1230)) (mrg (mrg c1231 c1232) (mrg c1233 c1234)))) (mrg (mrg (mrg c1235 (mrg c1236 c1237)) (mrg (mrg c1238 c1239) (mrg c1240 c1241))) (mrg (mrg (mrg c1242 c1243) (mrg c1244 c1245)) (mrg (mrg c1246 c1247) (mrg c1248 c1249))))) (mrg (mrg (mrg (mrg c1250 (mrg c1251 c1252)) (mrg (mrg c1253 c1254) (mrg c1255 c1256))) (mrg (mrg (mrg c1257 c1258) (mrg c1259 c1260)) (mrg (mrg c1261 c1262) (mrg c1263 c1264)))) (mrg (mrg (mrg c1265 (mrg c1266 c1267)) (mrg (mrg c1268 c1269) (mrg c1270 c1271))) (mrg (mrg (mrg c1272 c1273) (mrg c1274 c1275)) (mrg (mrg c1276 c1277) (mrg c1278 c1279))))))) (mrg (mrg (mrg (mrg (mrg (mrg c1280 (mrg c1281 c1282)) (mrg (mrg c1283 c1284) (mrg c1285 c1286))) (mrg (mrg (mrg c1287 c1288) (mrg c1289 c1290)) (mrg (mrg c1291 c1292) (mrg c1293 c1294)))) (mrg (mrg (mrg c1295 (mrg c1296 c1297)) (mrg (mrg c1298 c1299) (mrg c1300 c1301))) (mrg (mrg (mrg c1302 c1303) (mrg c1304 c1305)) (mrg (mrg c1306 c1307) (mrg c1308 c1309))))) (mrg (mrg (mrg (mrg c1310 (mrg c1311 c1312)) (mrg (mrg c1313 c1314) (mrg c1315 c1316))) (mrg (mrg (mrg c1317 c1318) (mrg c1319 c1320)) (mrg (mrg c1321 c1322) (mrg c1323 c1324)))) (mrg (mrg (mrg c1325 (mrg c1326 c1327)) (mrg (mrg c1328 c1329) (mrg c1330 c1331))) (mrg (mrg (mrg c1332 c1333) (mrg c1334 c1335)) (mrg (mrg c1336 c1337) (mrg c1338 c1339)))))) (mrg (mrg (mrg (mrg (mrg c1340 (mrg c1341 c1342)) (mrg (mrg c1343 c1344) (mrg c1345 c1346))) (mrg (mrg (mrg c1347 c1348) (mrg c1349 c1350)) (mrg (mrg c1351 c1352) (mrg c1353 c1354)))) (mrg (mrg (mrg c1355 (mrg c1356 c1357)) (mrg (mrg c1358 c1359) (mrg c1360 c1361))) (mrg (mrg (mrg c1362 c1363) (mrg c1364 c1365)) (mrg (mrg c1366 c1367) (mrg c1368 c1369))))) (mrg (mrg (mrg (mrg c1370 (mrg c1371 c1372)) (mrg (mrg c1373 c1374) (mrg c1375 c1376))) (mrg (mrg (mrg c1377 c1378) (mrg c1379 c1380)) (mrg (mrg c1381 c1382) (mrg c1383 c1384)))) (mrg (mrg (mrg c1385 (mrg c1386 c1387)) (mrg (mrg c1388 c1389) (mrg c1390 c1391))) (mrg (mrg (mrg c1392 c1393) (mrg c1394 c1395)) (mrg (mrg c1396 c1397) (mrg c1398 c1399)))))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c1400 (mrg c1401 c1402)) (mrg (mrg c1403 c1404) (mrg c1405 c1406))) (mrg (mrg (mrg c1407 c1408) (mrg c1409 c1410)) (mrg (mrg c1411 c1412) (mrg c1413 c1414)))) (mrg (mrg (mrg c1415 (mrg c1416 c1417)) (mrg (mrg c1418 c1419) (mrg c1420 c1421))) (mrg (mrg (mrg c1422 c1423) (mrg c1424 c1425)) (mrg (mrg c1426 c1427) (mrg c1428 c1429))))) (mrg (mrg (mrg (mrg c1430 (mrg c1431 c1432)) (mrg (mrg c1433 c1434) (mrg c1435 c1436))) (mrg (mrg (mrg c1437 c1438) (mrg c1439 c1440)) (mrg (mrg c1441 c1442) (mrg c1443 c1444)))) (mrg (mrg (mrg c1445 (mrg c1446 c1447)) (mrg (mrg c1448 c1449) (mrg c1450 c1451))) (mrg (mrg (mrg c1452 c1453) (mrg c1454 c1455)) (mrg (mrg c1456 c1457) (mrg c1458 c1459)))))) (mrg (mrg (mrg (mrg (mrg c1460 (mrg c1461 c1462)) (mrg (mrg c1463 c1464) (mrg c1465 c1466))) (mrg (mrg (mrg c1467 c1468) (mrg c1469 c1470)) (mrg (mrg c1471 c1472) (mrg c1473 c1474)))) (mrg (mrg (mrg c1475 (mrg c1476 c1477)) (mrg (mrg c1478 c1479) (mrg c1480 c1481))) (mrg (mrg (mrg c1482 c1483) (mrg c1484 c1485)) (mrg (mrg c1486 c1487) (mrg c1488 c1489))))) (mrg (mrg (mrg (mrg c1490 (mrg c1491 c1492)) (mrg (mrg c1493 c1494) (mrg c1495 c1496))) (mrg (mrg (mrg c1497 c1498) (mrg c1499 c1500)) (mrg (mrg c1501 c1502) (mrg c1503 c1504)))) (mrg (mrg (mrg c1505 (mrg c1506 c1507)) (mrg (mrg c1508 c1509) (mrg c1510 c1511))) (mrg (mrg (mrg c1512 c1513) (mrg c1514 c1515)) (mrg (mrg c1516 c1517) (mrg c1518 c1519))))))) (mrg (mrg (mrg (mrg (mrg (mrg c1520 (mrg c1521 c1522)) (mrg (mrg c1523 c1524) (mrg c1525 c1526))) (mrg (mrg (mrg c1527 c1528) (mrg c1529 c1530)) (mrg (mrg c1531 c1532) (mrg c1533 c1534)))) (mrg (mrg (mrg c1535 (mrg c1536 c1537)) (mrg (mrg c1538 c1539) (mrg c1540 c1541))) (mrg (mrg (mrg c1542 c1543) (mrg c1544 c1545)) (mrg (mrg c1546 c1547) (mrg c1548 c1549))))) (mrg (mrg (mrg (mrg c1550 (mrg c1551 c1552)) (mrg (mrg c1553 c1554) (mrg c1555 c1556))) (mrg (mrg (mrg c1557 c1558) (mrg c1559 c1560)) (mrg (mrg c1561 c1562) (mrg c1563 c1564)))) (mrg (mrg (mrg c1565 (mrg c1566 c1567)) (mrg (mrg c1568 c1569) (mrg c1570 c1571))) (mrg (mrg (mrg c1572 c1573) (mrg c1574 c1575)) (mrg (mrg c1576 c1577) (mrg c1578 c1579)))))) (mrg (mrg (mrg (mrg (mrg c1580 (mrg c1581 c1582)) (mrg (mrg c1583 c1584) (mrg c1585 c1586))) (mrg (mrg (mrg c1587 c1588) (mrg c1589 c1590)) (mrg (mrg c1591 c1592) (mrg c1593 c1594)))) (mrg (mrg (mrg c1595 (mrg c1596 c1597)) (mrg (mrg c1598 c1599) (mrg c1600 c1601))) (mrg (mrg (mrg c1602 c1603) (mrg c1604 c1605)) (mrg (mrg c1606 c1607) (mrg c1608 c1609))))) (mrg (mrg (mrg (mrg c1610 (mrg c1611 c1612)) (mrg (mrg c1613 c1614) (mrg c1615 c1616))) (mrg (mrg (mrg c1617 c1618) (mrg c1619 c1620)) (mrg (mrg c1621 c1622) (mrg c1623 c1624)))) (mrg (mrg (mrg (mrg c1625 c1626) (mrg c1627 c1628)) (mrg (mrg c1629 c1630) (mrg c1631 c1632))) (mrg (mrg (mrg c1633 c1634) (mrg c1635 c1636)) (mrg (mrg c1637 c1638) (mrg c1639 c1640)))))))))

end Erdos677HighMFiniteBand2pow30To2pow32

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1.H2 := by
  intro k m n hk hmn hlo hstrip
  exact Erdos677HighMFiniteBand2pow30To2pow32.band (by omega) (by
    have := le_trans hstrip (min_le_right _ _)
    omega) (le_trans hstrip (min_le_left _ _)) hmn
