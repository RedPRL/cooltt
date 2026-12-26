{
  description = "cooltt: Experimental implementation of Cartesian cubical type theory";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b1b875982b17dabde9b4a37f3e229e74913e6db3";
    flake-utils.url = "github:numtide/flake-utils";

    bantorra-src = {
      url = "github:RedPRL/bantorra/1e78633d9a2ef7104552a24585bb8bea36d4117b";
      flake = false;
    };
    kado-src = {
      url = "github:RedPRL/kado/65573a1c0f14f6b09836f8ae317fda17f5900968";
      flake = false;
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
      bantorra-src,
      kado-src,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        op = pkgs.ocamlPackages;

        bantorra = op.buildDunePackage {
          pname = "bantorra";
          version = "0.1.0";
          src = bantorra-src;
          propagatedBuildInputs = [
            op.bwd
            op.yuujinchou
            op.ezjsonm
            op.findlib
          ];
        };

        kado = op.buildDunePackage {
          pname = "kado";
          version = "0.0";
          src = kado-src;
          propagatedBuildInputs = [
            op.bwd
            op.ppx_deriving
            op.uuseg
            op.uutf
          ];
        };

        cooltt = op.buildDunePackage {
          pname = "cooltt";
          version = "0.0";
          src = ./.;
          nativeBuildInputs = [ op.menhir ];
          propagatedBuildInputs = [
            op.ppx_deriving
            bantorra
            op.bwd
            op.cmdliner
            op.containers
            op.ezjsonm
            op.menhirLib
            op.uuseg
            op.uutf
            op.yuujinchou
            kado
          ];
        };
      in
      {
        packages.default = cooltt;
        devShells.default = pkgs.mkShell {
          inputsFrom = [ cooltt ];
          buildInputs = [
            pkgs.fd
            pkgs.nixpkgs-fmt
          ];
        };
      }
    );
}
