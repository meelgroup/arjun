{
  description = "Minimal independent set calculator and CNF minimizer";
  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs/nixpkgs-unstable";
    meel-cadiback = {
      url = "github:meelgroup/cadiback/main";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # meel-cadiback already depends on meel-cadical; reuse that exact input
    # rather than declaring our own, so flake.lock pins a single revision.
    meel-cadical.follows = "meel-cadiback/meel-cadical";
    cryptominisat = {
      url = "github:msoos/cryptominisat/master";
      inputs.nixpkgs.follows = "nixpkgs";
      # cryptominisat pulls in meel-cadiback (and, transitively, meel-cadical)
      # too; point it at ours so the whole tree shares one of each.
      inputs.meel-cadiback.follows = "meel-cadiback";
    };
    sbva = {
      url = "github:meelgroup/sbva/master";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    treedecomp = {
      url = "github:meelgroup/treedecomp/main";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };
  outputs =
    {
      self,
      nixpkgs,
      meel-cadical,
      meel-cadiback,
      cryptominisat,
      sbva,
      treedecomp,
    }:
    let
      inherit (nixpkgs) lib;
      systems = lib.intersectLists lib.systems.flakeExposed lib.platforms.linux;
      forAllSystems = lib.genAttrs systems;
      nixpkgsFor = forAllSystems (system: nixpkgs.legacyPackages.${system});
      fs = lib.fileset;
      arjun-package =
        {
          stdenv,
          fetchFromGitHub,
          cmake,
          sbva,
          zlib,
          gmp,
          mpfr,
          meel-cadiback,
          pkg-config,
          meel-cadical,
          cryptominisat5,
          treedecomp,
        }:
        stdenv.mkDerivation {
          name = "arjun";
          src = fs.toSource {
            root = ./.;
            fileset = fs.unions [
              ./CMakeLists.txt
              ./cmake
              ./src
              ./arjunConfig.cmake.in
              ./scripts
            ];
          };
          nativeBuildInputs = [
            cmake
            pkg-config
          ];
          cmakeFlags = [
            "-Dcadical_DIR=${meel-cadical}/lib"
            "-Dcadical_SRC_DIR=${meel-cadical}/include"
            "-Dcadiback_DIR=${meel-cadiback}"
            "-Dcryptominisat5_DIR=${cryptominisat5}/lib/cmake/cryptominisat5"
            "-Dsbva_DIR=${sbva}/lib/cmake/sbva"
            "-Dtreedecomp_DIR=${treedecomp}/lib/cmake/treedecomp"
          ];
          buildInputs = [
            zlib
            sbva
            gmp
            mpfr
            meel-cadiback
            meel-cadical
            cryptominisat5
            treedecomp
          ];
        };
    in
    {
      packages = forAllSystems (
        system:
        let
          arjun = nixpkgsFor.${system}.callPackage arjun-package {
            meel-cadical = meel-cadical.packages.${system}.meel-cadical;
            meel-cadiback = meel-cadiback.packages.${system}.meel-cadiback;
            cryptominisat5 = cryptominisat.packages.${system}.cryptominisat5;
            sbva = sbva.packages.${system}.sbva;
            treedecomp = treedecomp.packages.${system}.treedecomp;
          };
        in
        {
          inherit arjun;
          default = arjun;
        }
      );
    };
}
