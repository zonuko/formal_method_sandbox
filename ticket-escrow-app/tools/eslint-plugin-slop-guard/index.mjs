const slopGuardPlugin = {
  rules: {
    "no-use-effect": {
      meta: {
        type: "problem",
        docs: {
          description:
            "Disallow React useEffect inside UI components; use explicit event handlers or external store adapters.",
        },
        schema: [],
      },
      create(context) {
        return {
          CallExpression(node) {
            if (node.callee.type === "Identifier" && node.callee.name === "useEffect") {
              context.report({
                node,
                message:
                  "useEffect is forbidden by slop-guard. Trigger actions from explicit user events or store subscriptions.",
              });
            }
            if (
              node.callee.type === "MemberExpression" &&
              node.callee.property.type === "Identifier" &&
              node.callee.property.name === "useEffect"
            ) {
              context.report({
                node,
                message: "React.useEffect is forbidden by slop-guard.",
              });
            }
          },
        };
      },
    },
    "no-raw-timers": {
      meta: {
        type: "problem",
        docs: {
          description: "Disallow raw setTimeout/setInterval in UI components.",
        },
        schema: [],
      },
      create(context) {
        return {
          CallExpression(node) {
            if (
              node.callee.type === "Identifier" &&
              (node.callee.name === "setTimeout" || node.callee.name === "setInterval")
            ) {
              context.report({
                node,
                message: `${node.callee.name} is forbidden in UI by slop-guard.`,
              });
            }
          },
        };
      },
    },
    "no-comments": {
      meta: {
        type: "problem",
        docs: {
          description:
            "Disallow prose comments in UI code; keep specs in feature-map.json and verified-core.",
        },
        schema: [],
      },
      create(context) {
        return {
          Program() {
            const sourceCode = context.sourceCode;
            for (const comment of sourceCode.getAllComments()) {
              context.report({
                loc: comment.loc,
                message:
                  "Comments are forbidden in packages/ui/src by slop-guard (avoid stale prose).",
              });
            }
          },
        };
      },
    },
  },
};

export default slopGuardPlugin;
