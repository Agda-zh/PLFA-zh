{
  description = "PLFA-zh development environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    agdalicious.url = "github:CuSO4Deposit/agdalicious/9218103436885c1b2214e414d27b271b98a13a6e";
  };

  outputs =
    {
      self,
      nixpkgs,
      agdalicious,
    }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
    in
    {
      devShells = nixpkgs.lib.genAttrs systems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.mkShell {
            name = "plfa-zh";
            packages = [
              pkgs.agdaPackages.agda.unwrapped.bin
              agdalicious.packages.${system}.agdalicious-lsp
              pkgs.bundler
              pkgs.cabal-install
              pkgs.cacert
              pkgs.curl
              pkgs.epubcheck
              pkgs.ghc
              pkgs.git
              pkgs.gnumake
              pkgs.nodejs
              pkgs.pkg-config
              pkgs.ruby
              pkgs.zlib
            ];
            shellHook = ''
              root="$PWD"
              while [ ! -f "$root/flake.nix" ] && [ "$root" != "/" ]; do
                root="$(dirname "$root")"
              done
              if [ -f "$root/flake.nix" ]; then
                export AGDA_DIR="$root/.agda"
                export LD_LIBRARY_PATH="${pkgs.curl.out}/lib''${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
                mkdir -p "$AGDA_DIR"
                printf '%s\n' "$root/standard-library/standard-library.agda-lib" > "$AGDA_DIR/libraries"
                printf '%s\n' "$root/src/plfa.agda-lib" >> "$AGDA_DIR/libraries"
                printf '%s\n' "standard-library" "plfa" > "$AGDA_DIR/defaults"
                if [ ! -f "$root/standard-library/standard-library.agda-lib" ]; then
                  echo "warning: standard-library submodule is missing; run: git submodule update --init" >&2
                fi
                [ -d "$root/node_modules" ] || echo "note: run 'npm install' for the Node.js build dependencies" >&2
                [ -f "$root/Gemfile.lock" ] || echo "note: run 'bundle install' for the Ruby test dependencies" >&2
              fi
            '';
          };
        }
      );
    };
}
